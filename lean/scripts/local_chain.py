"""Shared local Anvil harness for the focused standard contract checks."""

import json
import os
from pathlib import Path
import subprocess
import sys
import time


rpc = None
admin = "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266"
member = "0x70997970C51812dc3A010C7d01b50e0d17dc79C8"


def cast(*args):
    return subprocess.check_output(["cast", *args], text=True, timeout=10).strip()


def tx(*args, sender=admin):
    receipt = json.loads(cast("send", "--rpc-url", rpc, "--unlocked",
                              "--from", sender, "--json", *args))
    assert receipt["status"] == "0x1", receipt
    return receipt["contractAddress"], int(receipt["gasUsed"], 16)


def call(*args):
    return cast("call", "--rpc-url", rpc, *args)


def refused(*args, sender=admin, error=None):
    result = subprocess.run(["cast", "call", "--rpc-url", rpc, "--from", sender, *args],
                            capture_output=True, text=True, timeout=10)
    expected = cast("sig", error)[2:] if error else "revert"
    assert result.returncode and expected in result.stderr.lower(), (args, result.stderr)


def artifact(name):
    return json.loads((Path(sys.argv[1]) / f"{name}.json").read_text())


def deploy(name, args="0x"):
    contract, cost = tx("--create", artifact(name)["bytecode"] + args[2:])
    size = (len(cast("code", contract, "--rpc-url", rpc)) - 2) // 2
    assert 0 < size <= 24576
    print(name, size, "runtime bytes,", cost, "creation gas")
    return contract


def instances(name, signature):
    """Create independent instances with one implementation and the original ABI arguments."""
    if "--proxy" not in sys.argv:
        return (lambda args: deploy(name, args),
                lambda args: refused("--create", artifact(name)["bytecode"] + args[2:]))

    def methods(contract):
        return {item["name"] for item in artifact(contract)["abi"] if item["type"] == "function"}

    logic = deploy(name + "Impl")
    assert methods(name + "Impl") == methods(name) | {"initialize"}
    assert set(artifact(name + "Impl")["calls"]) == set(artifact(name)["calls"])
    selector = cast("sig", signature)

    def payload(args):
        return cast("abi-encode", "proxy(address,bytes)", logic, selector + args[2:])

    def create(args):
        refused(logic, selector + args[2:])
        target = deploy("ERC1967Proxy", payload(args))
        refused(target, selector + args[2:])
        return target

    def invalid(args):
        refused("--create", artifact("ERC1967Proxy")["bytecode"] + payload(args)[2:])

    return create, invalid


def local(run, env, default, *, fork="prague"):
    global rpc
    port = os.getenv(env, default)
    rpc = f"http://127.0.0.1:{port}"
    with subprocess.Popen([
        "timeout", "120s", "anvil", "--silent", "--host", "127.0.0.1",
        "--port", port, "--hardfork", fork,
    ]) as node:
        try:
            time.sleep(0.6)
            if node.poll() is not None:
                raise RuntimeError("Anvil failed to start")
            run()
        finally:
            node.terminate()
