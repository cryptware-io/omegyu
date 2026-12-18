// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

interface Asset {
    function decimals() external view returns (uint8);
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address owner, address to, uint256 amount) external returns (bool);
}

/// Same external assumptions as the Lean examples. The token must transfer
/// the full amount, return a boolean and leave other balances intact.
abstract contract Settlement {
    error Reentered();
    error TransferFailed();

    bool private transient entered;

    modifier guarded() {
        require(!entered, Reentered());
        entered = true;
        _;
        entered = false;
    }

    function collect(address token, uint256 amount) internal {
        require(Asset(token).transferFrom(msg.sender, address(this), amount), TransferFailed());
    }

    function pay(address token, address recipient, uint256 amount) internal {
        require(Asset(token).transfer(recipient, amount), TransferFailed());
    }
}
