// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

import {Settlement} from "./Settlement.sol";

contract Airdrop is Settlement {
    error InvalidToken();
    error AlreadyClaimed();
    error InvalidProof();

    event Claimed(uint256 indexed index, address indexed account, uint256 amount);

    address public immutable token;
    bytes32 public immutable merkleRoot;
    mapping(uint256 => uint256) private claimed;

    constructor(address asset, bytes32 root) {
        require(asset != address(0), InvalidToken());
        token = asset;
        merkleRoot = root;
    }

    function isClaimed(uint256 index) public view returns (bool) {
        return claimed[index >> 8] & (1 << (index & 255)) != 0;
    }

    function claim(uint256 index, address account, uint256 amount, bytes32[] calldata proof) external guarded {
        require(!isClaimed(index), AlreadyClaimed());
        bytes32 hash = keccak256(abi.encodePacked(keccak256(abi.encode(index, account, amount))));
        for (uint256 i; i < proof.length; ++i) {
            bytes32 other = proof[i];
            hash = hash < other ? keccak256(abi.encode(hash, other)) : keccak256(abi.encode(other, hash));
        }
        require(hash == merkleRoot, InvalidProof());
        claimed[index >> 8] |= 1 << (index & 255);
        pay(token, account, amount);
        emit Claimed(index, account, amount);
    }
}
