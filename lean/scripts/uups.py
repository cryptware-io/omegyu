"""Deploy, initialize and upgrade the generated UUPS counter on disposable Anvil."""

import json
import urllib.request

import local_chain
from local_chain import admin, artifact, call, cast, deploy, local, member, refused, tx


def run():
    slot = "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc"
    zero = "0x" + "00" * 20
    init = "initialize(address)"
    upgrade = "upgradeToAndCall(address,bytes)"
    proxy = artifact("ERC1967Proxy")
    assert [x for x in proxy["abi"] if x["type"] == "fallback"] == [
        {"type": "fallback", "stateMutability": "payable"}]
    assert all(x["type"] != "function" for x in proxy["abi"])
    one = deploy("CounterV1")
    two = deploy("CounterV2")
    payload = cast("calldata", init, admin)

    def args(target, data):
        return cast("abi-encode", "init(address,bytes)", target, data)

    def reject_init(target, data):
        refused("--create", proxy["bytecode"] + args(target, data)[2:])

    reject_init(one, "0x")
    reject_init(one, cast("calldata", init, zero))
    reject_init(member, payload)
    refused(one, payload)
    refused(one, upgrade, two, "0x")
    assert call(one, "proxiableUUID()(bytes32)") == slot
    target = deploy("ERC1967Proxy", args(one, payload))

    def active(impl):
        raw = cast("storage", "--rpc-url", local_chain.rpc, target, slot)
        assert int(raw, 16) == int(impl, 16)

    def owner(holder):
        assert call(target, "owner()(address)").lower() == holder.lower()

    def count(n):
        assert call(target, "count()(uint256)") == str(n)

    active(one)
    owner(admin)
    count(0)
    assert call(target, "UPGRADE_INTERFACE_VERSION()(string)").strip('"') == "5.0.0"
    refused(target, "proxiableUUID()")
    refused(target, payload)
    refused(target, "reset()")
    refused(target, upgrade, member, "0x")
    refused(target, upgrade, target, "0x")
    refused(target, upgrade, two, "0x", "--value", "1")
    refused(target, upgrade, two, "0x1234")
    refused(target, "increment()", sender=member)
    print("Increment V1", *(tx(target, "increment()")[1] for _ in range(2)))
    count(2)

    # The forwarding path must bubble every byte of this custom error.
    data = cast("calldata", "increment()")
    request = {"jsonrpc": "2.0", "id": 1, "method": "eth_call",
               "params": [{"from": member, "to": target, "data": data}, "latest"]}
    http = urllib.request.Request(local_chain.rpc, json.dumps(request).encode(),
                                  {"Content-Type": "application/json"})
    with urllib.request.urlopen(http, timeout=5) as res:
        failure = json.load(res)["error"]["data"]
    assert failure == cast("calldata", "OwnableUnauthorizedAccount(address)", member)

    # A wrong UUID and an initializer that changes the slot must both fail.
    bad = "0x" + "aa" * 20
    cast("rpc", "--rpc-url", local_chain.rpc, "anvil_setCode", bad, "0x60205ff3")
    refused(target, upgrade, bad, "0x")
    cast("rpc", "--rpc-url", local_chain.rpc, "anvil_setCode", bad, "0x5f7f" + slot[2:] + "5500")
    reject_init(bad, payload)
    active(one)
    tx(target, "transferOwnership(address)", member)
    refused(target, upgrade, two, "0x", sender=member)
    owner(admin)
    tx(target, "acceptOwnership()", sender=member)
    owner(member)
    refused(target, upgrade, two, "0x")
    print("Upgrade", tx(target, upgrade, two, "0x", sender=member)[1])
    active(two)
    count(2)
    owner(member)
    refused(target, init, admin, sender=member)
    refused(target, "reset()")
    print("Increment V2", *(tx(target, "increment()", sender=member)[1] for _ in range(2)))
    count(4)
    migration = cast("calldata", "reset()")
    refused(target, upgrade, one, migration, sender=member)
    active(two)
    count(4)
    tx(target, upgrade, one, "0x", sender=member)
    active(one)
    print("Upgrade and reset", tx(target, upgrade, two, migration, sender=member)[1])
    active(two)
    count(0)
    owner(member)
    step = "migrateV2(uint256)"
    refused(two, step, "3", sender=member)
    refused(target, step, "3")
    tx(target, "increment()", sender=member)
    tx(target, upgrade, one, "0x", sender=member)
    # Fail inside the migration after acquiring the version word.
    overflow = cast("calldata", step, str(2**256 - 1))
    failure = json.loads(cast("send", "--rpc-url", local_chain.rpc, "--unlocked",
                              "--from", member, "--json", "--gas-limit", "500000",
                              target, upgrade, two, overflow))
    assert failure["status"] == "0x0"
    active(one)
    count(1)
    data = cast("calldata", step, "3")
    print("Upgrade and migrate", tx(target, upgrade, two, data, sender=member)[1])
    active(two)
    count(4)
    refused(target, step, "3", sender=member)
    refused(target, upgrade, two, data, sender=member)
    owner(member)
    count(4)
    release = deploy("Release")
    approved = deploy("Release")
    setup = cast("calldata", "initialize(address,address)", member, approved)
    refused(release, setup)
    target = deploy("ERC1967Proxy", args(release, setup))
    active(release)
    refused(target, "owner()")
    refused(target, setup)
    refused(target, upgrade, approved, "0x")
    refused(target, upgrade, two, "0x", sender=member)
    print("Candidate", *(tx(target, "candidate()")[1] for _ in range(2)))
    print("Approved upgrade", tx(target, upgrade, approved, "0x", sender=member)[1])
    active(approved)
    assert call(target, "candidate()(address)").lower() == approved.lower()
    assert call(target, "executor()(address)").lower() == member.lower()
    print("UUPS passed")


local(run, "UUPS_PORT", "17634")
