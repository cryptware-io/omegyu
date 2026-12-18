// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;

// Only the Foundry cheatcodes used by this project.
interface Vm {
    function getCode(string calldata path) external view returns (bytes memory);
    function getDeployedCode(string calldata path) external view returns (bytes memory);
    function load(address target, bytes32 slot) external view returns (bytes32);
    function startBroadcast() external;
    function stopBroadcast() external;
}

abstract contract Artifacts {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    // CREATE takes creation code followed by ABI arguments without a selector.
    function deploy(string memory path, bytes memory arguments) internal returns (address instance) {
        bytes memory init = bytes.concat(vm.getCode(path), arguments);
        assembly ("memory-safe") {
            instance := create(0, add(init, 32), mload(init))
            if iszero(instance) {
                let ptr := mload(0x40)
                returndatacopy(ptr, 0, returndatasize())
                revert(ptr, returndatasize())
            }
        }
        require(instance.code.length > 0, "empty runtime");
    }
}
