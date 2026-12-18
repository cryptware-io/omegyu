"""Check ERC-4626 settlement and the configuration of two independent vaults."""

from local_chain import admin, call, cast, deploy, instances, local, member, tx


def run():
    cash = cast("abi-encode", "init(uint256)", str(10**9))
    first, second = deploy("Token", cash), deploy("Token", cash)
    create, invalid = instances("Vault", "initialize(address)")

    def args(asset):
        return cast("abi-encode", "init(address)", asset)

    invalid(args(member))
    vault = create(args(first))
    other = create(args(second))
    assert call(vault, "asset()(address)").lower() == first.lower()
    assert call(other, "asset()(address)").lower() == second.lower()
    assert call(vault, "decimals()(uint8)") == "24"

    def amount(target, method, *values):
        return int(call(target, method + "(uint256)", *values).split()[0])

    tx(first, "approve(address,uint256)", vault, "2000")
    deposit = "deposit(uint256,address)"
    print("Deposit", *(tx(vault, deposit, "1000", admin)[1] for _ in range(2)))
    assert amount(vault, "totalAssets()") == 2000
    assert amount(vault, "balanceOf(address)", admin) == 2 * 10**9
    assert amount(first, "balanceOf(address)", vault) == 2000
    withdraw = "withdraw(uint256,address,address)"
    print("Withdraw", *(tx(vault, withdraw, "500", member, admin)[1] for _ in range(2)))
    assert amount(vault, "totalAssets()") == 1000
    assert amount(first, "balanceOf(address)", member) == 1000
    assert amount(second, "balanceOf(address)", member) == 0
    assert amount(other, "totalSupply()") == amount(other, "totalAssets()") == 0
    print("Vault passed")


local(run, "VAULT_PORT", "17640")
