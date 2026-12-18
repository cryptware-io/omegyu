// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

contract Delegation {
    event Permission(address indexed principal, address indexed operator, bytes32 indexed scope, uint256 expiry);

    mapping(address => mapping(address => mapping(bytes32 => uint256))) private grants;

    function grant(address operator, bytes32 scope, uint256 expiry) external {
        grants[msg.sender][operator][scope] = expiry;
        emit Permission(msg.sender, operator, scope, expiry);
    }

    function allowed(address principal, address operator, bytes32 scope) external view returns (bool) {
        return block.timestamp < grants[principal][operator][scope];
    }
}
