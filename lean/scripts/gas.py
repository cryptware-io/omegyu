"""Measure deployment and first and repeat use on a local Prague chain."""

from pathlib import Path
import sys

from local_chain import admin, cast, deploy, local, tx

other = "0x00000000000000000000000000000000000b0b01"


def report(target, name, *args):
    print(" ", name, tx(target, *args)[1])


def transfers(name, signature, *owners):
    token = deploy(name, cast("abi-encode", signature, *owners, str(10**24)))
    for use in ("first", "repeat"):
        report(token, f"transfer, {use}", "transfer(address,uint256)", other, "1000")
    return token


def vault(name, token):
    target = deploy(name, cast("abi-encode", "c(address)", token))
    tx(token, "approve(address,uint256)", target, "1000000000")
    for use in ("first", "repeat"):
        report(target, f"deposit, {use}", "deposit(uint256,address)", "1000", admin)
    for amount in ("500", "1500"):
        report(target, f"withdraw {amount}", "withdraw(uint256,address,address)", amount, admin, admin)


def stored():
    target = deploy("Stored")
    long = "y" * 70
    profile = f"({long},[1,2,3],[x,{long}],7)"
    for i, value in enumerate((profile, profile, "(b,[9],[],8)", profile), 1):
        report(target, f"profile write {i}", "setProfile((string,uint256[],string[],uint256))", value)
    report(target, "read", "profile()")
    for key, kind, field in ((long, "string", "Name"), ("[1,2,3]", "uint256[]", "List")):
        for value in ("1", "2"):
            report(target, f"{kind} write {value}", f"put{field}({kind},uint256)", key, value)
        report(target, f"{kind} read", f"of{field}({kind})", key)
        if kind == "string":
            report(target, "short key", "putName(string,uint256)", "Ada", "1")


def books():
    target = deploy("Books")
    for field, price, read in (("Order", "Price", "price"), ("Quote", "QuotePrice", "quotePrice")):
        change = f"set{field}(uint256,(uint256,uint256,address,uint256))"
        report(target, f"{field} first", change, "1", f"(5,6,{other},7)")
        report(target, f"{field} repeat", change, "1", f"(8,9,{admin},10)")
        report(target, f"{field} one", f"set{price}(uint256,uint256)", "1", "11")
        report(target, f"{field} read", f"{read}(uint256)", "1")


def run():
    transfers("Token", "c(uint256)")
    token = transfers("ManagedToken", "c(address,uint256)", admin)
    root = Path(sys.argv[1])
    vault("Vault", token)
    if (root / "VaultOpen.json").exists():
        vault("VaultOpen", token)
    wrapped = deploy("Wrapped")
    for use in ("first", "repeat"):
        report(wrapped, f"deposit, {use}", "deposit()", "--value", "1000")
    report(wrapped, "ether alone", "--value", "1000")
    report(wrapped, "withdraw", "withdraw(uint256)", "500")
    if (root / "Stored.json").exists():
        stored()
    if (root / "Books.json").exists():
        books()


local(run, "GAS_PORT", "8599")
