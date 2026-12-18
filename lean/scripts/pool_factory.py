"""Check canonical deployment and independent CREATE3 address derivation on Anvil."""

from local_chain import admin, artifact, call, cast, deploy, local, member, refused, tx


def run():
    factory = artifact("PoolFactory")
    assert factory["calls"] == ["CREATE2", "*"] and not factory["sendsEther"]
    methods = {entry["name"] for entry in factory["abi"] if entry["type"] == "function"}
    assert methods == {"getPool", "createPool"}
    pair_type = "((address,address,(uint256,uint256,uint256)))"
    lookup = "getPool" + pair_type + "(address)"
    create = "createPool" + pair_type
    zero = "0x" + "00" * 20
    cash = cast("abi-encode", "init(uint256)", str(10**25))
    x, y = sorted([deploy("Token", cash), deploy("Token", cash)], key=lambda a: int(a, 16))
    manager = deploy("PoolFactory")

    def find(pair):
        return call(manager, lookup, pair).lower()

    def predict(pair):
        args = cast("abi-encode", "init" + pair_type, pair)
        salt = cast("keccak", args)
        fixed = "21c35dbe1b344a2488cf3321d6ce542f8e9f305544ff09e4993a62319a497c1f"
        relay = cast("keccak", "0xff" + manager[2:] + salt[2:] + fixed)[-40:]
        return "0x" + cast("keccak", "0xd694" + relay + "01")[-40:]

    for invalid in (f"({x},{x},(0,1,1))", f"({x},{admin},(0,1,1))",
                    f"({x},{y},(0,1,10))", f"({x},{y},(100,2,2))"):
        refused(manager, create, invalid)
        assert find(invalid) == zero

    registry = {}
    for amp, scale, sender in [(0, 1, admin), (100, 10**12, member), (50, 10**12, admin)]:
        pair = f"({x},{y},({amp},{scale},1))"
        flipped = f"({y},{x},({amp},1,{scale}))"
        expected = predict(pair)
        assert find(pair) == find(flipped) == zero
        assert expected not in registry.values()
        cost = tx(manager, create, flipped, sender=sender)[1]
        assert find(pair) == find(flipped) == expected
        installed = call(expected, cast("calldata", "pair()"))
        assert installed == cast("abi-encode", "init" + pair_type, pair)
        refused(manager, create, pair)
        refused(manager, create, flipped, sender=member)
        registry[pair] = expected
        for key, deployed in registry.items():
            assert find(key) == deployed
        print("Create pool", amp, expected, cost)
        for token in [x, y]:
            tx(token, "approve(address,uint256)", expected, str(10**19))
        tx(expected, "seed(uint256,uint256,uint256)", "1000000",
           str(10**6 * scale), str(2**256 - 1))
        assert int(call(expected, "reserveX()(uint256)").split()[0]) == 1000000
    print("PoolFactory passed")


local(run, "POOL_FACTORY_PORT", "17638")
