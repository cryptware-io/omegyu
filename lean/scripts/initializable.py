"""Exercise direct and CREATE3 proxy deployment with separate token ledgers."""

import local_chain
from local_chain import admin, artifact, call, cast, deploy, local, member, refused, tx


def methods(name):
    return {item["name"] for item in artifact(name)["abi"] if item["type"] == "function"}


def run():
    init = "initialize(address,uint256)"
    zero = "0x" + "00" * 20
    slot = "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc"

    direct = deploy("ManagedToken", cast("abi-encode", "init(address,uint256)", admin, "10"))
    print("Managed direct mint", *(tx(direct, "mint(address,uint256)", member, "2")[1]
                                   for _ in range(2)))

    def parameters(target, recipient, amount):
        data = cast("calldata", init, recipient, str(amount))
        return cast("abi-encode", "proxy(address,bytes)", target, data)

    assert methods("TokenImpl") == methods("Token") | {"initialize"}
    assert methods("ManagedTokenImpl") == methods("ManagedToken") | {"initialize"}
    assert methods("TokenFactory") == {"predict", "issue"}
    fixed = deploy("TokenImpl")
    refused(fixed, init, admin, "10")
    token = deploy("ERC1967Proxy", parameters(fixed, member, 90))
    assert call(token, "totalSupply()(uint256)") == "90"
    assert call(token, "balanceOf(address)(uint256)", member) == "90"
    refused(token, init, admin, "10")
    print("Fixed transfers", *(tx(token, "transfer(address,uint256)", admin, "1",
                                    sender=member)[1] for _ in range(2)))

    logic = deploy("ManagedTokenImpl")
    refused(logic, init, admin, "10")
    refused("--create", artifact("ERC1967Proxy")["bytecode"] + parameters(logic, zero, 8)[2:])
    factory = deploy("TokenFactory", cast("abi-encode", "factory(address)", logic))

    def predict(sender, number):
        key = cast("keccak", cast("abi-encode", "salt(address,uint256)", sender, number))
        digest = "21c35dbe1b344a2488cf3321d6ce542f8e9f305544ff09e4993a62319a497c1f"
        relay = cast("keccak", "0xff" + factory[2:] + key[2:] + digest)[-40:]
        addr = "0x" + cast("keccak", "0xd694" + relay + "01")[-40:]
        assert call(factory, "predict(address,uint256)(address)", sender, number).lower() == addr
        return addr

    issue = "issue(uint256,uint256)"
    instances = []
    for user, number, amount in [(admin, "7", "100"), (admin, "8", "55"), (member, "7", "22")]:
        addr = predict(user, number)
        print("CREATE3 proxy", tx(factory, issue, number, amount, sender=user)[1])
        assert addr not in instances
        instances.append(addr)
        installed = cast("storage", "--rpc-url", local_chain.rpc, addr, slot)
        assert int(installed, 16) == int(logic, 16)
        assert call(addr, "owner()(address)").lower() == user.lower()
        assert call(addr, "pendingOwner()(address)").lower() == zero
        assert call(addr, "paused()(bool)") == "false"
        assert call(addr, "totalSupply()(uint256)") == amount
        assert call(addr, "balanceOf(address)(uint256)", user) == amount
        refused(addr, init, admin, "1")
        refused(factory, issue, number, "1", sender=user)

    first, second, third = instances
    refused(first, "pause()", sender=member)
    refused(first, "mint(address,uint256)", admin, "2", sender=member)
    print("Proxy mint", *(tx(first, "mint(address,uint256)", member, "2")[1] for _ in range(2)))
    tx(first, "pause()")
    refused(first, "transfer(address,uint256)", member, "1")
    assert call(second, "paused()(bool)") == "false"
    assert call(third, "totalSupply()(uint256)") == "22"
    tx(first, "unpause()")
    tx(first, "transferOwnership(address)", member)
    tx(first, "acceptOwnership()", sender=member)
    refused(first, "pause()")
    tx(first, "renounceOwnership()", sender=member)
    refused(first, init, admin, "1")
    assert call(first, "owner()(address)").lower() == zero
    assert call(second, "owner()(address)").lower() == admin.lower()
    assert call(logic, "totalSupply()(uint256)") == "0"
    print("Initializable passed")


local(run, "INITIALIZABLE_PORT", "17639")
