"""Test typed native functions on disposable Osaka Anvil using the emitted artifacts."""

import hashlib

from local_chain import call, cast, deploy, local, refused, tx


def check(target, signature, args, expected, measure=True):
    actual = call(target, signature, *args)
    assert actual == expected, (signature, actual, expected)
    if measure:
        print(signature, *(tx(target, signature, *args)[1] for _ in range(2)))


def dynamic(data):
    return cast("abi-encode", "f(bytes)", data)


def word(n):
    return f"0x{n:064x}"


def basic():
    probe = deploy("Native")
    double = deploy("DoubleHash")
    for data in [b"abc", b"", bytes(range(255))]:
        digest = hashlib.sha256(data).digest()
        ripemd = hashlib.new("ripemd160", data).hexdigest()
        args = ["0x" + data.hex()]
        measure = data == b"abc"
        check(probe, "hash(bytes)", args, "0x" + digest.hex(), measure)
        check(probe, "ripemd(bytes)", args, "0x" + "00" * 12 + ripemd, measure)
        check(probe, "echo(bytes)", args, dynamic(args[0]), measure)
        check(double, "hash256(bytes)", args, "0x" + hashlib.sha256(digest).hexdigest(), measure)

    power = "powMod(bytes,bytes,bytes)"
    check(probe, power, ["0x03", "0x05", "0x0007"], dynamic("0x0005"))
    check(probe, power, ["0x", "0x", "0x"], dynamic("0x"), False)
    check(probe, power, ["0x" + "00" * 1023 + "03", "0x05", "0x07"], dynamic("0x05"), False)
    refused(probe, power, "0x01", "0x" + "ff" * 1025, "0x00", error="PrecompileFailed(address,bytes)")

    recover = "recover(bytes32,bool,uint256,uint256)"
    d = "0x38d18acb67d25c8bb9942764b62f18e17054f66a817bd4295423adf9ed98873e"
    s = "0x789d1dd423d25f0772d2748d60f7e4b81bb14d086eba8e8e8efb6dcff8a4ae02"
    check(probe, recover, [d, "false", d, s], word(0xceaccac640adf55b2028469bd36ba501f28b699d))
    refused(probe, recover, d, "true", "0", "0", error="InvalidSignature()")

    # P-256 signature over d produced independently by Python cryptography.
    verify = "verify(bytes32,uint256,uint256,uint256,uint256)"
    r = "0x9bd7c3915f07c5aacfbaf162b6f2d5838ca0fc334f69b8750c6473f7201e5d18"
    s = "0x3bfe334d1bc42e4b068a78f7e59cdb1c40bcc39677efa2f2a1ae4ad1b2451495"
    x = "0x419a6a646ddb817dd6b0978611a826aae0d21379246bfd4473a92894502b3348"
    y = "0x332544cf1102f584545c9fb1954c2fd513c6d072f3dee1e2db1d6c81b09214b2"
    check(probe, verify, [d, r, s, x, y], word(1))
    check(probe, verify, [d, r, "0", x, y], word(0), False)


def curves():
    probe = deploy("Curves")
    check(probe, "bnAdd(uint256,uint256)", ["1", "2"], word(1))
    check(probe, "bnMul(uint256)", ["2"], word(1))
    check(probe, "bnMul(uint256)", ["3"], word(0), False)
    refused(probe, "bnAdd(uint256,uint256)", "1", "1", error="PrecompileFailed(address,bytes)")
    for op in ["bnPairing", "g1Add", "g2Add", "pairing", "mapFp", "mapFp2"]:
        check(probe, op + "()", [], word(1))
    for op in ["g1Msm", "g2Msm"]:
        check(probe, op + "(uint256)", ["1"], word(1))


def mixed():
    probe = deploy("MixedNative")
    digest = hashlib.blake2b(b"abc").digest()
    words = [int.from_bytes(digest[i:i+8], "little") for i in range(0, 64, 8)]
    expected = "0x" + "".join(word(w)[2:] for w in words)
    check(probe, "compress(uint64)", ["0x636261"], expected)
    commitment = bytes([0xc0]) + bytes(47)
    versioned = "0x01" + hashlib.sha256(commitment).hexdigest()[2:]
    check(probe, "verify(bytes32)", [versioned], word(1))
    refused(probe, "verify(bytes32)", word(0), error="PrecompileFailed(address,bytes)")


def run():
    basic()
    curves()
    mixed()


local(run, "NATIVE_PORT", "17632", fork="osaka")
