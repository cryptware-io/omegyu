// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;

import {Artifacts} from "./Artifacts.sol";

interface ICounter {
    function count() external view returns (uint256);
    function increment() external;
}

interface IOwnedCounter is ICounter {
    function initialize(address owner) external;
    function owner() external view returns (address);
    function upgradeToAndCall(address implementation, bytes calldata data) external payable;
    function migrateV2(uint256 extra) external;
    function reset() external;
}

contract DeployCounter is Artifacts {
    function run(uint256 initial) external returns (address counter) {
        vm.startBroadcast();
        counter = deploy("artifacts/Counter.json", abi.encode(initial));
        vm.stopBroadcast();
        require(ICounter(counter).count() == initial, "wrong initial count");
    }
}

abstract contract CounterProxy is Artifacts {
    bytes32 internal constant IMPLEMENTATION_SLOT = bytes32(uint256(keccak256("eip1967.proxy.implementation")) - 1);
    string internal constant PROXY = "artifacts/ERC1967Proxy.json";
    string internal constant V1 = "artifacts/CounterV1.json";
    string internal constant V2 = "artifacts/CounterV2.json";

    function createProxy(address implementation, address owner) internal returns (address) {
        bytes memory init = abi.encodeCall(IOwnedCounter.initialize, (owner));
        return deploy(PROXY, abi.encode(implementation, init));
    }

    // These implementations have exactly one immutable word, their own
    // address. Fill the last word of the zeroed template before comparing.
    function checkInstallation(address proxy, address implementation, string memory path) internal view {
        require(proxy.codehash == keccak256(vm.getDeployedCode(PROXY)), "unexpected proxy");
        require(
            vm.load(proxy, IMPLEMENTATION_SLOT) == bytes32(uint256(uint160(implementation))), "stale implementation"
        );
        bytes memory runtime = vm.getDeployedCode(path);
        require(runtime.length >= 32, "missing immutable");
        assembly ("memory-safe") {
            mstore(add(runtime, mload(runtime)), and(implementation, 0xffffffffffffffffffffffffffffffffffffffff))
        }
        require(implementation.codehash == keccak256(runtime), "unexpected implementation");
    }

    function migrate(address proxy, address implementation, uint256 extra) internal {
        bytes memory data = abi.encodeCall(IOwnedCounter.migrateV2, (extra));
        IOwnedCounter(proxy).upgradeToAndCall(implementation, data);
    }
}

contract DeployProxy is CounterProxy {
    function run(address owner) external returns (address implementation, address proxy) {
        require(owner != address(0), "zero owner");
        vm.startBroadcast();
        implementation = deploy(V1, "");
        proxy = createProxy(implementation, owner);
        vm.stopBroadcast();
        checkInstallation(proxy, implementation, V1);
        require(IOwnedCounter(proxy).owner() == owner, "wrong owner");
    }
}

contract UpgradeCounter is CounterProxy {
    function run(address proxy, address expectedV1, uint256 extra) external returns (address implementation) {
        checkInstallation(proxy, expectedV1, V1);
        IOwnedCounter counter = IOwnedCounter(proxy);
        require(counter.owner() == msg.sender, "sender must own the proxy");
        uint256 expected = counter.count() + extra;

        vm.startBroadcast();
        implementation = deploy(V2, "");
        migrate(proxy, implementation, extra);
        vm.stopBroadcast();

        checkInstallation(proxy, implementation, V2);
        require(counter.count() == expected && counter.owner() == msg.sender, "unexpected migration");
    }
}
