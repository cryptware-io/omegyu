"""Run the emitted ManagedLimit against OpenZeppelin Contracts 5.7.0 on local Anvil."""

import hashlib
import json
from pathlib import Path
import sys
import tarfile

from local_chain import admin, call, cast, deploy, local, member, refused, tx
import local_chain


def run():
    artifact = json.loads((Path(sys.argv[1]) / "ManagedLimit.json").read_text())
    package = Path(sys.argv[2])
    digest = "ab2a1b476b9e2d84225454eca21783805db5754b5f8dfb3d6fca05341b00b8ea"
    assert hashlib.sha256(package.read_bytes()).hexdigest() == digest
    with tarfile.open(package) as archive:
        manager = json.load(archive.extractfile("package/build/contracts/AccessManager.json"))
        interface = json.load(archive.extractfile("package/build/contracts/IAccessManaged.json"))
    for entry in interface["abi"]:
        if entry["type"] == "error" and entry["name"] == "AccessManagedRequiredDelay":
            continue  # Only declarations emitted by the target.
        [actual] = [x for x in artifact["abi"] if x.get("name") == entry["name"]]
        assert actual["type"] == entry["type"]
        assert actual.get("stateMutability") == entry.get("stateMutability")
        for fields in ["inputs", "outputs"]:
            def wire(item):
                return [(p["type"], p.get("indexed")) for p in item.get(fields, [])]
            assert wire(actual) == wire(entry)

    def init(code, owner):
        return code + cast("abi-encode", "init(address)", owner)[2:]

    oz = init(manager["bytecode"], admin)
    first, cost = tx("--create", oz)
    print("AccessManager", cost, "creation gas")
    refused("--create", init(artifact["bytecode"], member))
    target, cost = tx("--create", init(artifact["bytecode"], first))
    size = len(artifact["deployedBytecode"]) // 2 - 1
    assert size <= 24576
    print("ManagedLimit", size, "runtime bytes,", cost, "creation gas")
    exercise(target, first, oz)

    first, _ = tx("--create", oz)
    logic = deploy("ManagedLimitImpl")
    refused(logic, "initialize(address)", first)

    def payload(address):
        data = cast("calldata", "initialize(address)", address)
        return cast("abi-encode", "proxy(address,bytes)", logic, data)

    code = local_chain.artifact("ERC1967Proxy")["bytecode"]
    refused("--create", code + payload(member)[2:])
    proxy = deploy("ERC1967Proxy", payload(first))
    refused(proxy, "initialize(address)", first)
    exercise(proxy, first, oz)
    assert call(logic, "authority()(address)").lower() == "0x" + "00" * 20
    print("AccessManager interop passed")


def exercise(target, first, oz):
    assert call(target, "authority()(address)").lower() == first.lower()
    rotate = "updateAuthority(address,address)"
    refused(target, "setAuthority(address)", first)
    refused(first, rotate, target, member)

    def idle():
        assert call(target, "isConsumingScheduledOp()(bytes4)") == "0x00000000"

    setter = "setLimit(uint256)"
    idle()
    refused(target, setter, "1", sender=member)
    print("Immediate", *(tx(target, setter, v)[1] for v in ["1", "2"]))
    selector = cast("sig", setter)
    tx(first, "setTargetFunctionRole(address,bytes4[],uint64)", target, f"[{selector}]", "42")
    tx(first, "grantRole(uint64,address,uint32)", "42", member, "60")
    refused(target, setter, "3")
    for value in ["3", "4"]:
        raw = cast("calldata", setter, value)
        data = raw + "deadc0de"
        schedule = tx(first, "schedule(address,bytes,uint48)", target, data, "0", sender=member)[1]
        refused(target, data, sender=member)
        cast("rpc", "--rpc-url", local_chain.rpc, "evm_increaseTime", "61")
        cast("rpc", "--rpc-url", local_chain.rpc, "evm_mine")
        refused(target, raw, sender=member)
        refused(target, data + "00", sender=member)
        delayed = tx(target, data, sender=member)[1]
        print("Scheduled", schedule, "manager gas,", delayed, "target gas")
        assert call(target, "limit()(uint256)") == value
        idle()
        refused(target, data, sender=member)
    second, _ = tx("--create", oz)
    print("Rotation", tx(first, rotate, target, second)[1], tx(second, rotate, target, first)[1])
    refused(second, rotate, target, second)
    assert call(target, "authority()(address)").lower() == first.lower()


local(run, "ACCESS_PORT", "17632")
