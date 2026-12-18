"""Exercise an isolated market against two deployed ERC-20s on Prague Anvil."""

import local_chain
from local_chain import admin, artifact, call, cast, deploy, instances, local, member, refused, tx

wad = 10**18
scale = 10**36
maximum = 2**256 - 1
keeper = "0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC"


def words(address, sig, *args):
    data = call(address, cast("calldata", sig, *map(str, args)))[2:]
    assert len(data) % 64 == 0
    return tuple(int(data[i:i+64], 16) for i in range(0, len(data), 64))


def divided(x, d):
    return (x + d - 1) // d


def borrowing(supplied, debt):
    usage = debt * wad // supplied if supplied else 0
    below = min(usage, 8 * wad // 10)
    return 100000000 + below * 2000000000 // wad + (usage - below) * 50000000000 // wad


def accrue(market, now):
    supplied, _, debt, _, last = market
    assert now >= last
    first = borrowing(supplied, debt) * (now - last)
    second = first * first // (2 * wad)
    third = second * first // (3 * wad)
    return debt * (first + second + third) // wad


def run():
    cash = cast("abi-encode", "init(uint256)", str(10**15))
    loan, pledge = deploy("Token", cash), deploy("Token", cash)
    feed = deploy("TestPrice")
    set_price = "setPrice(uint256)"
    print("Price", tx(feed, set_price, str(scale // 2))[1], tx(feed, set_price, str(scale))[1])
    abi = artifact("Lending")
    methods = {entry["name"] for entry in abi["abi"] if entry["type"] == "function"}
    assert methods == {"params", "market", "position", "isAuthorized", "borrowRate",
                       "setAuthorization", "accrueInterest", "supply", "withdraw", "borrow",
                       "repay", "supplyCollateral", "withdrawCollateral", "liquidate"}
    assert abi["calls"] == ["transferFrom(address,address,uint256)",
                            "transfer(address,uint256)", "price()"]

    def params(collateral=pledge, price=feed, lltv=8*wad//10, target=8*wad//10, jump=50000000000):
        return cast("abi-encode", "init((address,address,address,uint256,(uint256,uint256,uint256,uint256)))",
                    f"({loan},{collateral},{price},{lltv},(100000000,{target},2000000000,{jump}))")

    signature = "initialize((address,address,address,uint256,(uint256,uint256,uint256,uint256)))"
    create, invalid = instances("Lending", signature)
    for bad in [params(loan), params(price=member), params(lltv=wad),
                params(target=0), params(jump=2000000000)]:
        invalid(bad)
    host = create(params())
    assert call(host, cast("calldata", "params()")) == params()
    supply = "supply(uint256,uint256,uint256,address)"
    withdraw = "withdraw(uint256,uint256,uint256,address,address)"
    borrow = "borrow(uint256,uint256,uint256,address,address)"
    repay = "repay(uint256,uint256,uint256,address)"
    deposit = "supplyCollateral(uint256,address)"
    remove = "withdrawCollateral(uint256,address,address)"
    grant = "setAuthorization(address,bool)"
    sale = "liquidate(address,uint256,uint256,uint256,uint256)"
    approve = "approve(address,uint256)"
    transfer = "transfer(address,uint256)"

    def balance(asset, who):
        return words(asset, "balanceOf(address)", who)[0]

    def market():
        return words(host, "market()")

    def position(who):
        return words(host, "position(address)", who)

    def transact(method, *args, sender=admin):
        return tx(host, method, *map(str, args), sender=sender)[1]

    def backed():
        assets, shares, debt, units, _ = market()
        balances = [position(who) for who in (admin, member, keeper)]
        assert sum(b[0] for b in balances) == shares
        assert sum(b[1] for b in balances) == units
        assert sum(b[2] for b in balances) == balance(pledge, host)
        assert debt <= assets and assets - debt <= balance(loan, host)
        assert (debt == 0) == (units == 0)
        assert words(host, "borrowRate()") == (borrowing(assets, debt),)

    for token in [loan, pledge]:
        for who in [member, keeper]:
            tx(token, transfer, who, str(10**12))
        for who in [admin, member, keeper]:
            tx(token, approve, host, str(maximum), sender=who)
    refused(host, supply, "1", "1", "0", admin)
    refused(host, supply, "1", "0", "1000001", admin)
    print("Supply", transact(supply, 500000000, 0, 0, admin),
          transact(supply, 500000000, 0, 0, admin))
    transact(supply, 0, 10**15, 10**9, keeper, sender=keeper)
    print("Pledge", transact(deposit, 10**9, member, sender=member),
          transact(deposit, 10**9, member, sender=member))
    refused(host, borrow, "1000", "0", str(maximum), member, admin)
    refused(host, borrow, "1600000001", "0", str(maximum), member, member, sender=member)
    transact(grant, keeper, "true", sender=member)
    print("Borrow", transact(borrow, 800000000, 0, maximum, member, member, sender=keeper),
          transact(borrow, 790000000, 0, maximum, member, member, sender=keeper))
    transact(grant, keeper, "false", sender=member)
    refused(host, remove, "1", member, keeper, sender=keeper)
    refused(host, remove, "100000000", member, member, sender=member)
    refused(host, withdraw, "500000000", "0", str(maximum), admin, admin)
    refused(host, sale, member, "100", "0", "1", str(maximum))
    backed()
    print("Repay", transact(repay, 50000000, 0, 0, member, sender=member),
          transact(repay, 50000000, 0, 0, member, sender=member))
    print("Release", transact(remove, 10000000, member, member, sender=member),
          transact(remove, 10000000, member, member, sender=member))
    print("Withdraw", transact(withdraw, 100000000, 0, maximum, admin, admin),
          transact(withdraw, 100000000, 0, maximum, admin, admin))
    backed()
    assert words(host, "borrowRate()")[0] > 1700000000
    for seconds in [86400, 31536000]:
        old = market()
        cast("rpc", "--rpc-url", local_chain.rpc, "evm_setNextBlockTimestamp", str(old[4] + seconds))
        print("Accrue", transact("accrueInterest()"))
        new = market()
        interest = accrue(old, new[4])
        assert interest > 0 and new[0] == old[0] + interest and new[2] == old[2] + interest
        assert (new[1], new[3]) == (old[1], old[3])
    backed()
    tx(feed, set_price, str(scale // 2))
    refused(host, sale, member, "10000", "0", "0", "1")
    bonus = wad * wad // (wad - (wad // 5) * 3 // 10)
    for exact_shares in [True, False]:
        old = market()
        collateral = position(member)[2]
        held = balance(pledge, keeper), balance(loan, keeper)
        fixed = old[3] // 10 if exact_shares else 0
        print("Liquidate", transact(sale, member, 0 if exact_shares else collateral,
                                    fixed, 1, maximum, sender=keeper))
        new = market()
        income = accrue(old, new[4])
        debt = old[2] + income
        if exact_shares:
            seized = (fixed * debt // old[3] * bonus // wad) * 2
            shares = fixed
        else:
            seized = collateral
            shares = divided(divided(divided(seized, 2) * wad, bonus) * old[3], debt)
        paid = divided(shares * debt, old[3])
        assert (balance(pledge, keeper), balance(loan, keeper)) == (held[0] + seized, held[1] - paid)
        loss = 0 if exact_shares else debt - paid
        assert loss >= 0 and new[0] == old[0] + income - loss and new[2] == debt - paid - loss
        backed()
    assert position(member) == (0, 0, 0) and market()[2:4] == (0, 0)
    print("Lending passed")


local(run, "LENDING_PORT", "17638")
