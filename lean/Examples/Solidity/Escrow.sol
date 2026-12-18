// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

import {Settlement} from "./Settlement.sol";

contract Escrow is Settlement {
    struct Terms {
        address token;
        address buyer;
        address seller;
        uint256 expiry;
    }

    error InvalidTerms();
    error NotBuyer();
    error Expired();
    error ZeroAmount();

    event Funded(uint256 amount);
    event Settled(address indexed recipient, uint256 amount);

    address private immutable token;
    address private immutable buyer;
    address private immutable seller;
    uint256 private immutable expiry;
    uint256 public balance;

    constructor(address asset, address beneficiary, uint256 deadline) {
        require(
            asset != address(0) && beneficiary != address(0) &&
            beneficiary != address(this) && block.timestamp < deadline,
            InvalidTerms()
        );
        token = asset;
        buyer = msg.sender;
        seller = beneficiary;
        expiry = deadline;
    }

    function terms() external view returns (Terms memory) {
        return Terms(token, buyer, seller, expiry);
    }

    function fund(uint256 amount) external guarded {
        require(msg.sender == buyer, NotBuyer());
        require(block.timestamp < expiry, Expired());
        require(amount != 0, ZeroAmount());
        balance += amount;
        collect(token, amount);
        emit Funded(amount);
    }

    function settle() external guarded {
        bool expired = expiry <= block.timestamp;
        require(expired || msg.sender == buyer, NotBuyer());
        uint256 amount = balance;
        require(amount != 0, ZeroAmount());
        balance = 0;
        address recipient = expired ? buyer : seller;
        pay(token, recipient, amount);
        emit Settled(recipient, amount);
    }
}
