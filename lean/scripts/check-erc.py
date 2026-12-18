"""Compare the Lean catalog and optional vault and token artifacts with OpenZeppelin."""

import collections
import difflib
from pathlib import Path
import json
import sys
import tarfile


def solidity_type(p):
    if p["type"].startswith("tuple"):
        return types(p["components"]) + p["type"][5:]
    return p["type"]


def types(params):
    return "(" + ",".join(map(solidity_type, params)) + ")"


def declaration(contract, entry):
    kind = entry["type"]
    line = f"{contract} {kind} {entry['name']}{types(entry['inputs'])}"
    if kind == "function":
        return f"{line} {entry['stateMutability']} {types(entry['outputs'])}"
    if kind == "event":
        assert not entry["anonymous"]
        flags = "".join("1" if p["indexed"] else "0" for p in entry["inputs"])
        return f"{line} [{flags}]"
    assert kind == "error"
    return line


def compare(reference, actual):
    if not reference or sorted(actual) != sorted(reference):
        for line in difflib.unified_diff(sorted(reference), sorted(actual), lineterm=""):
            print(line)
        sys.exit("ERC declarations differ")


def check_vault(reference, path):
    expected = [line for line in reference if line.startswith("IERC4626 ")]
    expected.extend([
        "IERC4626 function donate(uint256) nonpayable ()",
        "IERC4626 event Donated(address,uint256) [10]",
    ])
    actual = [
        declaration("IERC4626", entry)
        for entry in json.loads(Path(path).read_text())["abi"]
        if entry["type"] not in ("error", "constructor")
    ]
    compare(expected, actual)
    print("Vault implements IERC4626 with the donation extension")


def check_token(reference, path):
    expected = [line for line in reference if line.startswith("IERC20Metadata ")]
    actual = [
        declaration("IERC20Metadata", entry)
        for entry in json.loads(Path(path).read_text())["abi"]
        if entry["type"] not in ("error", "constructor")
    ]
    compare(expected, actual)
    print("Token implements IERC20Metadata")


def main():
    reference = []
    with tarfile.open(sys.argv[1]) as archive:
        assert json.load(archive.extractfile("package/package.json"))["version"] == "5.7.0"
        for member in archive:
            if not member.name.startswith("package/build/contracts/IERC"):
                continue
            abi = json.load(archive.extractfile(member))["abi"]
            reference.extend(declaration(Path(member.name).stem, entry) for entry in abi)
    actual = sys.stdin.read().splitlines()
    compare(reference, actual)
    if len(sys.argv) >= 3:
        check_vault(reference, sys.argv[2])
    if len(sys.argv) >= 4:
        check_token(reference, sys.argv[3])
    print(len({line.split()[0] for line in actual}), "interfaces",
          dict(collections.Counter(line.split()[1] for line in actual)))


if __name__ == "__main__":
    main()
