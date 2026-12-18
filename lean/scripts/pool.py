"""Exercise the pool, pricing, LP token and large products on local Prague Anvil."""

from stableswap import quote
from local_chain import admin, artifact, call, cast, deploy, instances, local, member, refused, tx


def run():
    limit = 2**256 - 1
    deadline = str(limit)
    cash = cast("abi-encode", "init(uint256)", str(limit))
    x, y = sorted([deploy("Token", cash), deploy("Token", cash)], key=lambda a: int(a, 16))
    seed = "seed(uint256,uint256,uint256)"
    join = "joinPool(uint256,uint256,uint256,uint256)"
    leave = "exitPool(uint256,uint256,uint256,uint256)"
    forward = "swapXForY(uint256,uint256,uint256,(uint256,uint256))"
    reverse = "swapYForX(uint256,uint256,uint256,(uint256,uint256))"
    approve = "approve(address,uint256)"
    transfer = "transfer(address,uint256)"
    initial = 10**18
    image = artifact("Pool")
    methods = {entry["name"] for entry in image["abi"] if entry["type"] == "function"}
    assert methods == {"pair", "reserveX", "reserveY", "seed", "joinPool", "exitPool",
                       "swapXForY", "swapYForX", "totalSupply", "balanceOf", "allowance",
                       "transfer", "approve", "transferFrom", "name", "symbol", "decimals"}
    assert image["calls"] == ["transferFrom(address,address,uint256)", "transfer(address,uint256)"]

    def pair(a, b, curve="(0,1,1)"):
        return cast("abi-encode", "init((address,address,(uint256,uint256,uint256)))",
                    f"({a},{b},{curve})")

    create, invalid = instances("Pool", "initialize((address,address,(uint256,uint256,uint256)))")
    for bad in [x, member]:
        invalid(pair(x, bad))
    invalid(pair(y, x))
    for curve in ["(0,2,1)", "(1,0,1)", "(20,2,2)", f"({2**126},1,1)"]:
        invalid(pair(x, y, curve))
    pool = create(pair(x, y))
    assert call(pool, cast("calldata", "pair()")) == pair(x, y)

    def uint(target, sig, *args):
        return int(call(target, sig + "(uint256)", *args).split()[0])

    def balance(token, account):
        return uint(token, "balanceOf(address)", account)

    def reserves():
        return uint(pool, "reserveX()"), uint(pool, "reserveY()")

    def supply():
        return uint(pool, "totalSupply()")

    def backed():
        assert reserves() == (balance(x, pool), balance(y, pool))
        assert supply() == balance(pool, admin) + balance(pool, member)

    for asset in [x, y]:
        tx(asset, transfer, member, str(2**215))
        tx(asset, approve, pool, deadline)
        tx(asset, approve, pool, deadline, sender=member)
    refused(pool, join, "1", "1", "1", deadline)
    refused(pool, seed, "0", "1", deadline)
    refused(pool, seed, str(limit // 1000 + 1), "1", deadline)
    refused(pool, seed, "1", "1", "0")
    print("Seed", tx(pool, seed, "1000000", "3000000", deadline)[1])
    assert supply() == initial and reserves() == (1000000, 3000000)
    refused(pool, seed, "1", "1", deadline)
    refused(pool, leave, str(initial), "0", "0", deadline, sender=member)
    backed()

    def swap(sig, dx):
        a, b = (x, y) if sig == forward else (y, x)
        old_in, old_out = balance(a, pool), balance(b, pool)
        held_in, held_out = balance(a, member), balance(b, member)
        dy = dx * 997 * old_out // (old_in * 1000 + dx * 997)
        refused(pool, sig, str(dx), str(dy + 1), deadline, "(0,0)", sender=member)
        refused(pool, sig, str(dx), "1", "0", "(0,0)", sender=member)
        gas = tx(pool, sig, str(dx), str(dy), deadline, "(0,0)", sender=member)[1]
        assert balance(a, member) == held_in - dx and balance(b, member) == held_out + dy
        assert balance(a, pool) == old_in + dx and balance(b, pool) == old_out - dy
        assert balance(a, pool) * balance(b, pool) >= old_in * old_out
        backed()
        return gas

    refused(pool, forward, "0", "0", deadline, "(0,0)")
    refused(pool, forward, "1000", "0", deadline, "(1,1)")
    for direction in [forward, reverse]:
        print(direction, swap(direction, 10000), swap(direction, 10000))

    def add(liquidity):
        old = supply()
        a, b = ((liquidity * n + old - 1) // old for n in reserves())
        refused(pool, join, str(liquidity), str(a - 1), str(b), deadline, sender=member)
        refused(pool, join, str(liquidity), str(a), str(b - 1), deadline, sender=member)
        prev = reserves()
        gas = tx(pool, join, str(liquidity), str(a), str(b), deadline, sender=member)[1]
        assert supply() == old + liquidity
        assert reserves() == (prev[0] + a, prev[1] + b)
        backed()
        return gas

    def remove(owner, liquidity):
        old = supply()
        a, b = (liquidity * n // old for n in reserves())
        refused(pool, leave, str(liquidity), str(a + 1), str(b), deadline, sender=owner)
        refused(pool, leave, str(liquidity), str(a), str(b + 1), deadline, sender=owner)
        prev = balance(x, owner), balance(y, owner)
        gas = tx(pool, leave, str(liquidity), str(a), str(b), deadline, sender=owner)[1]
        assert supply() == old - liquidity
        assert (balance(x, owner), balance(y, owner)) == (prev[0] + a, prev[1] + b)
        backed()
        return gas

    print("Join", add(initial // 3), add(initial // 4))
    prev = reserves()
    tx(pool, approve, member, str(initial // 5))
    tx(pool, "transferFrom(address,address,uint256)", admin, member, str(initial // 5), sender=member)
    assert reserves() == prev
    print("Exit", remove(member, initial // 3), remove(member, balance(pool, member)))
    print("Final exit", remove(admin, supply()))
    assert reserves() == (0, 0)
    print("Second seed", tx(pool, seed, str(2**210), str(2**211), deadline)[1])
    print("Wide product swaps", swap(forward, 2**200), swap(reverse, 2**201))
    print("Wide join and exit", add(initial // 4), remove(member, initial // 4))
    remove(admin, initial)
    assert reserves() == (0, 0)
    def stable(sig, dx):
        a, b, sx, sy = (x, y, unit, 1) if sig == forward else (y, x, 1, unit)
        old_in, old_out = balance(a, pool), balance(b, pool)
        prev_in, prev_out = balance(a, member), balance(b, member)
        d, dy = quote(100, sx, sy, old_in, old_out, dx)
        for cert in [(d, dy + 1), (d, dy - 1), (d + 1, dy), (d - 1, dy)]:
            refused(pool, sig, str(dx), "0", deadline, str(cert).replace(" ", ""), sender=member)
        cert = f"({d},{dy})"
        refused(pool, sig, str(dx), str(dy + 1), deadline, cert, sender=member)
        gas = tx(pool, sig, str(dx), str(dy), deadline, cert, sender=member)[1]
        assert balance(a, member) == prev_in - dx and balance(b, member) == prev_out + dy
        assert balance(a, pool) == old_in + dx and balance(b, pool) == old_out - dy
        refused(pool, sig, str(dx), "0", deadline, cert, sender=member)
        backed()
        return gas

    unit = 10**12
    args = pair(x, y, f"(100,{unit},1)")
    previous = pool
    pool = create(args)
    assert call(previous, cast("calldata", "pair()")) == pair(x, y)
    assert call(pool, cast("calldata", "pair()")) == args
    for asset in [x, y]:
        tx(asset, approve, pool, deadline)
        tx(asset, approve, pool, deadline, sender=member)
    refused(pool, seed, str(2**127 // unit + 1), "1", deadline)
    print("Stable seed", tx(pool, seed, str(10**22), str(10**34), deadline)[1])
    print("Stable forward", stable(forward, 10**20), stable(forward, 10**21))
    print("Stable reverse", stable(reverse, 10**32), stable(reverse, 10**33))
    print("Stable join", add(initial // 3), add(initial // 4))
    print("Stable exit", remove(member, initial // 3), remove(member, balance(pool, member)))
    remove(admin, initial)
    assert reserves() == (0, 0)
    print("Second stable seed", tx(pool, seed, str(10**22), str(10**34), deadline)[1])
    print("Pool passed")


local(run, "POOL_PORT", "17636")
