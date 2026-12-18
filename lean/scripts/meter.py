"""Check the Lean meter against Geth's Prague transition tool.

From lean/ after building Tests.Gas.Bounds, run
lake env python3 scripts/meter.py with Geth's evm on PATH.
Pass --wrapped to check only Wrapped's creation and call history.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


# Geth signs only the in-memory fixture. Scalar one identifies the sender
# in Tests.Gas.Transaction. Never use this public test account on a network.
TEST_SIGNER = f"0x{1:064x}"
ZERO = "0x" + "00" * 32
ENV = {
    "currentCoinbase": "0x" + "00" * 20,
    "currentNumber": "0x1",
    "currentTimestamp": "0x1",
    "currentBaseFee": "0x0",
    "currentGasLimit": hex(30_000_000),
    "currentRandom": ZERO,
    "withdrawals": [],
    "currentExcessBlobGas": "0x0",
    "parentBeaconBlockRoot": ZERO,
}


def compare(sample, alloc, nonce):
    name = sample["name"]
    tx = {
        "type": "0x1",
        "chainId": "0x7a69",
        "secretKey": TEST_SIGNER,
        "gas": hex(sample["gas"]),
        "gasPrice": hex(sample["price"]),
        "input": sample["data"],
        "accessList": sample["access"],
        "to": sample["to"],
        "value": hex(sample["value"]),
        "nonce": hex(nonce),
        "r": "0x0",
        "s": "0x0",
        "v": "0x0",
    }
    if sample["code"] != "0x":
        alloc[tx["to"]] = {"balance": hex(sample["balance"]), "code": sample["code"]}
        if sample["child"] != "0x":
            alloc[f"0x{42:040x}"] = {"balance": "0x0", "code": sample["child"]}
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        subprocess.run([
            "evm", "--verbosity", "1", "t8n", "--state.fork", "Prague", "--state.chainid", "31337",
            "--input.env", "stdin", "--input.txs", "stdin", "--input.alloc", "stdin",
            "--output.basedir", directory, "--trace", "--trace.memory",
        ], input=json.dumps({"env": ENV, "alloc": alloc, "txs": [tx]}),
            text=True, timeout=10, check=True)
        result = json.loads((path / "result.json").read_text())
        assert not result.get("rejected"), (name, result.get("rejected"))
        receipt = result["receipts"][0]
        after = json.loads((path / "alloc.json").read_text())
        trace = next(path.glob("trace-*.jsonl")).read_text()
    gas = int(receipt["gasUsed"], 16)
    assert gas == sample["gasUsed"], (name, gas, sample["gasUsed"])
    assert bool(int(receipt["status"], 16)) == sample["status"], name
    if not sample["to"]:
        assert receipt["contractAddress"].lower() == sample["address"], name
    address = sample["address"].lower()
    target = after.get(address, after.get(address[2:], {}))
    assert int(target.get("balance", "0x0"), 16) == sample["targetBalance"], name
    assert target.get("code", "0x") == sample["targetCode"], name
    steps = [json.loads(row) for row in trace.splitlines()]
    # A trace can expose init output even when code deposit subsequently fails.
    if sample["output"] is not None:
        output = steps[-1]["output"].removeprefix("0x")
        assert "0x" + output == sample["output"], name
    # Geth can follow the pre-op sample with a second record for the fault.
    def duplicate(a, b):
        return "error" in b and all(a.get(k) == b[k] for k in ("depth", "pc", "gas", "op"))

    steps = [s for i, s in enumerate(steps)
             if "pc" in s and not (i and duplicate(steps[i - 1], s))]
    actual = [[s["depth"], s["pc"], len(s["stack"])] for s in steps]
    expected = [event[:3] for event in sample["trace"]]
    assert actual == expected, (name, actual[-4:], expected[-4:])
    assert int(steps[0]["gas"], 16) == sample["budget"], name
    active = {}
    for step, (depth, pc, _, words, debit) in zip(steps, sample["trace"], strict=True):
        # Geth records memory before expansion. The ledger records it after.
        assert step["memSize"] == 32 * active.get(depth, 0), (name, pc, step["memSize"])
        active[depth] = words
        active.pop(depth + 1, None)
        # Geth includes forwarded gas in CALL costs and exposes pre-fault
        # costs. The receipt and the resumed caller cover these separately.
        if step["opName"] not in {"CALL", "CALLCODE", "DELEGATECALL", "STATICCALL",
                                  "INVALID"} and "error" not in step:
            assert int(step["gasCost"], 16) == debit, (name, pc, step["gasCost"], debit)
    stack = max(len(s["stack"]) for s in steps)
    memory = max(s["memSize"] // 32 for s in steps)
    assert stack == sample["stack"], (name, stack, sample["stack"])
    assert memory == sample["memory"], (name, memory, sample["memory"])
    print(f"{name:18} {gas:7} gas  stack {stack:2}  memory {memory:2} words")
    return after


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wrapped", action="store_true", help="run the funded Wrapped history")
    command = ["lean", "--run", "scripts/Meter.lean"]
    if parser.parse_args().wrapped:
        command.append("--wrapped")
    output = subprocess.check_output(command, timeout=60, text=True)
    data = json.loads(output)
    for index, sample in enumerate(data["samples"]):
        if index == 0 or sample["code"] != "0x":
            alloc = {**data["system"], sample["sender"]: {"balance": hex(10_000 * 10 ** 18)}}
            nonce = 0
        alloc = compare(sample, alloc, nonce)
        nonce += 1


if __name__ == "__main__":
    run()
