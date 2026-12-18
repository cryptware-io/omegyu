"""Compare the Lean gas model with a disposable Prague execution client."""

import json
import socket
import subprocess
import time
import urllib.request


def rpc(method, *args):
    body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=args)).encode()
    req = urllib.request.Request(url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=5) as response:
        return json.loads(response.read())["result"]


def send(data, target=None):
    tx = dict(data=data, gas=hex(1000000), gasPrice=hex(2000000000))
    tx["from"] = rpc("eth_accounts")[0]
    if target:
        tx["to"] = target
    tx_hash = rpc("eth_sendTransaction", tx)
    for _ in range(100):
        receipt = rpc("eth_getTransactionReceipt", tx_hash)
        if receipt is not None:
            break
        time.sleep(0.03)
    else:
        raise TimeoutError(tx_hash)
    assert receipt["status"] == "0x1", receipt
    return receipt["contractAddress"], int(receipt["gasUsed"], 16)


with socket.socket() as probe:
    probe.bind(("127.0.0.1", 0))
    port = str(probe.getsockname()[1])
url = "http://127.0.0.1:" + port
with subprocess.Popen([
    "timeout", "110s", "anvil", "--silent", "--host", "127.0.0.1",
    "--port", port, "--hardfork", "prague", "--base-fee", "0",
]) as node:
    try:
        for _ in range(80):
            if node.poll() is not None:
                raise RuntimeError("Anvil stopped")
            try:
                print(rpc("web3_clientVersion"), flush=True)
                break
            except OSError:
                time.sleep(0.05)
        else:
            raise TimeoutError("Anvil did not start")
        check = subprocess.run(
            ["lake", "exe", "nativeGas", port], timeout=85, text=True, stdout=subprocess.PIPE)
        if check.returncode:
            raise RuntimeError(check.stdout)
        report = json.loads(check.stdout)
        print(report["probes"], "native calls")
        for example in report["examples"]:
            target, creation = send(example["creation"])
            assert target.lower() == example["address"] and creation == example["gas"]
            costs = [creation]
            for call in example["calls"]:
                query = dict(to=target, data=call["input"])
                query["from"] = rpc("eth_accounts")[0]
                assert rpc("eth_call", query, "latest") == call["output"]
                _, used = send(call["input"], target)
                assert used == call["gas"], (example["name"], used, call["gas"])
                costs.append(used)
            print(example["name"], "deployment and calls", costs)
    finally:
        node.terminate()
