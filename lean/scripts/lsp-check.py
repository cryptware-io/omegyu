#!/usr/bin/env python3
"""Checks, through Lean's language server, that what an author writes in a
contract is ordinary Lean: completion after `Event.emit (.`, `Error.revert (.`
and `state.` lists the author's constructors and fields, completion lists a
sum's constructors in code and the arms of its case analysis, the methods
left to implement of an interface and the methods of a handle,
go-to-definition on them lands on the author's declarations, an
implemented method and a handle's method on the interface's field, and
hover shows a type.  The value a constructor installed, read with
`immutable`, completes and resolves to its record's fields.

Usage: lsp-check.py DIRECTORY [TIMEOUT]

Writes a sample contract to DIRECTORY, runs `lake env lean --server` from
the package root (the parent of this script's directory), asks the server,
prints each answer and exits non-zero when one is wrong.  Build `Omegyu.Dsl.Packing` and `Omegyu.Std.ERC.Interfaces.ERC20` first.
"""

import json
import os
import subprocess
import sys
import threading
import time

SAMPLE = """\
import Omegyu.Dsl.Packing
import Omegyu.Std.ERC.Interfaces.ERC20

namespace Sample

open Omegyu Omegyu.Dsl

/-- An order. -/
structure Order where
  /-- What one unit costs. -/
  price : U256
  amount : U256
  deriving Storable, Value

/-- The sample's storage. -/
structure State where
  /-- What each account holds. -/
  balances : Address → U256
  orders : List Order
  deriving Storable

/-- The sample's events. -/
inductive Event where
  /-- Someone deposited. -/
  | Deposited (owner : Indexed Address) (amount : U256)
  | Withdrawn (owner : Indexed Address) (amount : U256)
  deriving Events

/-- The sample's errors. -/
inductive Error where
  /-- Not enough. -/
  | Insufficient (held needed : U256)
  | Closed
  deriving Errors

variable {V : Ty → Type} {ι : Operand}

def state : StoreOf State := Store.root State

def deposit : Action [U256, Order] Unit := fun amount (o : Order.Expr _) => do
  let held ← state.balances[caller].load
  require amount ≤ held else Error.revert (.Insufficient held amount)
  state.balances[caller] += o.price
  Event.emit (.Deposited caller amount)

/-- Where an order stands. -/
inductive Status where
  /-- Not filled yet. -/
  | pending
  /-- Filled, at a time. -/
  | filled (order : Order) (time : U256)
  /-- Cancelled, for a reason. -/
  | cancelled (reason : String)
  deriving Value

def fillNow (o : Order.Expr V) : Status.Expr V := .filled o timestamp

def standing (s : Status.Expr V) : Code V ι (Expr V .u256) :=
  s.cases
    { pending := pure 0, filled := fun o t => pure (o.price + t),
      cancelled := fun _ => pure 1 }

/-- A bank as its callers see it. -/
structure IBank where
  /-- What an account holds. -/
  held (account : Address) : View U256
  /-- Puts tokens in. -/
  put (amount : U256) : Call Unit
  deriving Interface

open Omegyu.Std (IERC20)

/-- The token the bank keeps. -/
def asset : IERC20.Handle V := ⟨caller⟩

def bank : IBank.Impl where
  held account := state.balances[account].load
  put amount := do
    let _ ← asset.transferFrom caller caller amount
    state.balances[caller] += amount

def peek (b : IBank.Handle V) : Code V ι (Expr V .u256) := b.held caller

/-- What the bank fixes when it deploys. -/
structure Terms where
  /-- Who may close the bank. -/
  keeper : Address
  /-- The most the bank holds. -/
  cap : U256
  deriving Value

def setup : Constructor [Address, U256] Terms := fun keeper cap => do
  return .mk keeper cap

/-- The fixed terms as callers read them. -/
structure IKeeper where
  /-- Who may close the bank. -/
  keeper : View Address
  /-- What the bank can still take. -/
  room (held : U256) : View U256
  deriving Interface

def kept : IKeeper.Impl.Given Terms where
  keeper := return (← immutable).keeper
  room held := do
    let t ← immutable
    return t.cap - held

def deployedBank : Contract :=
  (bank.module ++ kept.module).deployed "Bank" setup

mutual
  inductive Council where
    /-- A group of members. -/
    | quorum (members : List Member)

  inductive Member where
    /-- A direct signer. -/
    | signer (account : Address)
    /-- Delegate to a nested group. -/
    | committee (group : Council)
end

deriving instance Storable for Council, Member

def includes : Council.Fold Bool [Address] := fun who => {
  signer account := pure (who == account)
  committee found := pure found
  quorum members := members.fold false fun hit acc => pure (hit || acc) }

end Sample
"""


class Server:
    """A language server spoken to over JSON-RPC on its standard streams."""

    def __init__(self, root, timeout):
        self.timeout = timeout
        self.proc = subprocess.Popen(
            ["lake", "env", "lean", "--server"], cwd=root,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.next = 0
        self.answers = {}
        self.progress = {}
        self.lock = threading.Condition()
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        out = self.proc.stdout
        while True:
            length = None
            while True:
                line = out.readline()
                if not line:
                    return
                line = line.strip()
                if not line:
                    break
                if line.lower().startswith(b"content-length:"):
                    length = int(line.split(b":")[1])
            message = json.loads(out.read(length))
            with self.lock:
                if "id" in message and "method" not in message:
                    self.answers[message["id"]] = message
                elif message.get("method") == "$/lean/fileProgress":
                    params = message["params"]
                    self.progress[params["textDocument"]["uri"]] = params["processing"]
                self.lock.notify_all()

    def send(self, message):
        body = json.dumps(message).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.proc.stdin.flush()

    def notify(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def request(self, method, params):
        self.next += 1
        ident = self.next
        self.send({"jsonrpc": "2.0", "id": ident, "method": method, "params": params})
        deadline = time.time() + self.timeout
        with self.lock:
            while ident not in self.answers:
                if not self.lock.wait(deadline - time.time()):
                    raise TimeoutError(method)
            return self.answers.pop(ident).get("result")

    def wait_elaborated(self, uri):
        deadline = time.time() + self.timeout
        with self.lock:
            while self.progress.get(uri) != []:
                if not self.lock.wait(deadline - time.time()):
                    raise TimeoutError("elaboration")

    def close(self):
        self.proc.kill()


def position(text, line_marker, column_marker, after=True):
    """The position of `column_marker` in the first line containing
    `line_marker`, at its end when `after`, in UTF-16 code units."""
    for number, line in enumerate(text.splitlines()):
        if line_marker in line:
            index = line.index(column_marker, line.index(line_marker))
            if after:
                index += len(column_marker)
            return {"line": number, "character": len(line[:index].encode("utf-16-le")) // 2}
    raise KeyError(line_marker)


def line_of(text, marker):
    """The number of the first line containing `marker`."""
    for number, line in enumerate(text.splitlines()):
        if marker in line:
            return number
    raise KeyError(marker)


def main():
    directory = sys.argv[1]
    timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    path = os.path.join(os.path.abspath(directory), "LspSample.lean")
    with open(path, "w") as f:
        f.write(SAMPLE)
    uri = "file://" + path
    server = Server(root, timeout)
    failures = 0

    def check(name, ok, shown):
        nonlocal failures
        print(("ok    " if ok else "FAIL  ") + name + ": " + shown)
        if not ok:
            failures += 1

    try:
        server.request("initialize", {"processId": os.getpid(), "rootUri": "file://" + root,
                                      "capabilities": {}})
        server.notify("initialized", {})
        server.notify("textDocument/didOpen", {"textDocument": {
            "uri": uri, "languageId": "lean4", "version": 1, "text": SAMPLE}})
        server.wait_elaborated(uri)
        document = {"textDocument": {"uri": uri}}

        # Completion is asked where an author is typing: the last line of
        # `deposit` replaced by the unfinished line, the cursor after its
        # last dot.  Lean matches the whole identifier under the cursor, so
        # a finished name would only complete to itself.  `(.)` is a control:
        # Lean 4.36 completes nothing there for any inductive.
        last = "  Event.emit (.Deposited caller amount)"
        fill = "def fillNow (o : Order.Expr V) : Status.Expr V := .filled o timestamp"
        first = "    { pending := pure 0, filled := fun o t => pure (o.price + t),"
        arms = "      cancelled := fun _ => pure 1 }"
        held = "  held account := state.balances[account].load"
        call = "    let _ ← asset.transferFrom caller caller amount"
        peek = "def peek (b : IBank.Handle V) : Code V ι (Expr V .u256) := b.held caller"
        keeper = "  keeper := return (← immutable).keeper"
        room = "    return t.cap - held"
        erc20 = {"totalSupply", "balanceOf", "allowance", "transfer", "approve", "transferFrom"}
        # Each probe replaces a line by one or more and asks at the end of its
        # marker in the last.
        probes = [
            (held, held + "\n  p", "p", {"put"}),
            (call, "    let _ ← asset.", ".", erc20),
            (peek, peek.replace("b.held caller", "b."), ".", {"held", "put"}),
            (last, "  Event.emit <| .", ".", {"Deposited", "Withdrawn"}),
            (last, "  Event.emit (.D)", ".", {"Deposited"}),
            (last, "  require amount ≤ held else Error.revert <| .", ".",
             {"Insufficient", "Closed"}),
            (last, "  state.", ".", {"balances", "orders"}),
            (last, "  let p := o.", ".", {"price", "amount"}),
            (fill, "def fillNow (o : Order.Expr V) : Status.Expr V := Status.Expr.", ".",
             {"pending", "filled", "cancelled", "cases"}),
            (fill, "def fillNow (o : Order.Expr V) : Status.Expr V := .f", ".", {"filled"}),
            (arms, "      c }", "c", {"cancelled"}),
            (first, "    { pending := pure 0, ", ", ", {"filled", "cancelled"}),
            ("  committee found := pure found", "  comm", "comm", {"committee"}),
            # What the constructor installed keeps its record's fields, and
            # the handlers that read it complete as any others.
            (room, "    return t.", ".", {"keeper", "cap"}),
            (keeper, "  keeper := return (← immutable).", ".", {"keeper", "cap"}),
            (keeper, keeper + "\n  r", "r", {"room"}),
            (last, "  Event.emit (.)", ".", None),
        ]
        for k, (target, probe, marker, expected) in enumerate(probes):
            text = SAMPLE.replace(target + "\n", probe + "\n")
            probe_path = os.path.join(os.path.abspath(directory), f"LspProbe{k}.lean")
            with open(probe_path, "w") as f:
                f.write(text)
            probe_uri = "file://" + probe_path
            server.notify("textDocument/didOpen", {"textDocument": {
                "uri": probe_uri, "languageId": "lean4", "version": 1, "text": text}})
            server.wait_elaborated(probe_uri)
            asked = probe.split("\n")[-1]
            line = text.splitlines().index(asked)
            column = len(asked[:asked.rindex(marker) + len(marker)].encode("utf-16-le")) // 2
            result = server.request("textDocument/completion", {
                "textDocument": {"uri": probe_uri},
                "position": {"line": line, "character": column}})
            server.notify("textDocument/didClose", {"textDocument": {"uri": probe_uri}})
            items = result["items"] if isinstance(result, dict) else (result or [])
            labels = {item["label"] for item in items}
            name = f"completion at `{asked.strip()}`"
            if expected is None:
                print(f"note  {name}: {len(labels)} items, as for any inductive in Lean")
            else:
                check(name, expected <= labels,
                      f"{len(labels)} items, including {', '.join(sorted(labels & expected))}")

        definitions = [
            ("definition of `.Deposited`", ("(.Deposited caller", "Deposited", False),
             "| Deposited", "Someone deposited."),
            ("definition of `.Insufficient`", ("(.Insufficient held", "Insufficient", False),
             "| Insufficient", "Not enough."),
            ("definition of `balances` in `state.balances`",
             ("state.balances[caller].load", "balances", False), "balances : Address",
             "What each account holds."),
            ("definition of `price` in `o.price`", ("o.price", "price", False), "price : U256",
             "What one unit costs."),
            ("definition of `Event.emit`", ("Event.emit (.", "emit", False), "inductive Event",
             None),
            ("definition of `Error.revert`", ("Error.revert (.", "revert", False),
             "inductive Error", None),
            ("definition of `.filled`", (".filled o timestamp", "filled", False),
             "| filled", "Filled, at a time."),
            ("definition of `cases` in `s.cases`", ("  s.cases", "cases", False),
             "inductive Status", None),
            ("definition of the arm `filled`", ("{ pending := pure 0, filled", "filled", False),
             "| filled", "Filled, at a time."),
            ("definition of the fold type", ("includes : Council.Fold", "Fold", False),
             "inductive Council", None),
            ("definition of the group arm", ("quorum members :=", "quorum", False),
             "| quorum", "A group of members."),
            ("definition of the signer arm", ("signer account :=", "signer", False),
             "| signer", "A direct signer."),
            ("definition of the committee arm", ("committee found :=", "committee", False),
             "| committee", "Delegate to a nested group."),
            ("definition of the implemented `held`", ("  held account := state", "held", False),
             "  held (account : Address)", "What an account holds."),
            ("definition of the implemented `put`", ("  put amount := do", "put", False),
             "  put (amount : U256)", "Puts tokens in."),
            ("definition of `IBank.Impl`", ("def bank : IBank.Impl", "Impl", False),
             "structure IBank where", None),
            ("definition of `held` in `b.held`", ("b.held caller", "held", False),
             "  held (account : Address)", "What an account holds."),
            ("definition of `transferFrom` in `asset.transferFrom`",
             ("asset.transferFrom", "transferFrom", False), "  transferFrom («from» : Address)",
             "Moves tokens of `from`", "Omegyu/Std/ERC/Interfaces/ERC20.lean"),
            ("definition of `immutable`", ("let t ← immutable", "immutable", False),
             "def immutable {R", "The value the contract's constructor returned",
             "Omegyu/Dsl/Code.lean"),
            ("definition of `cap` in `t.cap`", ("return t.cap - held", "cap", False),
             "  cap : U256", "The most the bank holds."),
            ("definition of `keeper` in `(← immutable).keeper`",
             ("(← immutable).keeper", "keeper", False), "  keeper : Address",
             "Who may close the bank."),
            ("definition of `Constructor`", ("def setup : Constructor", "Constructor", False),
             "abbrev Constructor", "What runs once to set a contract up",
             "Omegyu/Dsl/Code.lean"),
            ("definition of `IKeeper.Impl.Given`", ("def kept : IKeeper.Impl.Given", "Given", False),
             "structure IKeeper where", None),
            ("definition of the implemented `room`", ("  room held := do", "room", False),
             "  room (held : U256)", "What the bank can still take."),
            ("definition of `deployed`", ("kept.module).deployed", "deployed", False),
             "def deployed (m : Module ι)", "Deploy behind a constructor",
             "Omegyu/Dsl/Code.lean"),
        ]
        for name, (line, column, after), target, doc, *source in definitions:
            here = position(SAMPLE, line, column, after)
            here["character"] += 1
            result = server.request("textDocument/definition", dict(document, position=here))
            links = result if isinstance(result, list) else ([result] if result else [])
            where_uri, where_text = uri, SAMPLE
            if source:
                where_path = os.path.join(root, source[0])
                where_uri = "file://" + where_path
                with open(where_path) as f:
                    where_text = f.read()
            lines = set()
            for link in links:
                where = link.get("targetSelectionRange") or link.get("range")
                if where and link.get("targetUri", link.get("uri")) == where_uri:
                    lines.add(where["start"]["line"])
            want = line_of(where_text, target)
            place = f"{source[0]}:" if source else "line "
            check(name, want in lines,
                  f"lands on {place}{sorted(l + 1 for l in lines)}, author's at {want + 1}")

            hover = server.request("textDocument/hover", dict(document, position=here))
            shown = hover["contents"]["value"] if hover else ""
            first = shown.strip().splitlines()[1] if shown.count("\n") > 1 else shown.strip()
            check("hover on " + name.split(" of ")[1], ":" in shown, first)
            if doc:
                check("documentation on " + name.split(" of ")[1], doc in shown, doc)
    finally:
        server.close()
    print(f"{failures} failed")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
