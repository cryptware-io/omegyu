// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";
import {Asset, Settlement} from "./Settlement.sol";

/// ERC-4626 and ERC-20 with explicit donation accounting. Unsolicited
/// token transfers do not change the exchange rate.
contract Vault is Settlement {
    error ERC20InvalidSender(address sender);
    error ERC20InvalidReceiver(address receiver);
    error ERC20InvalidApprover(address approver);
    error ERC20InvalidSpender(address spender);
    error ERC20InsufficientBalance(address sender, uint256 balance, uint256 needed);
    error ERC20InsufficientAllowance(address spender, uint256 allowance, uint256 needed);
    error CapacityExceeded();
    error ZeroShares();

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );
    event Donated(address indexed sender, uint256 assets);

    uint256 private constant VIRTUAL_SHARES = 1_000_000;
    uint256 private constant CAP = type(uint256).max / VIRTUAL_SHARES - 1;
    string public constant name = "Vault Share";
    string public constant symbol = "vAST";
    uint8 public immutable decimals;
    address public immutable asset;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalAssets;

    constructor(address token) {
        asset = token;
        decimals = Asset(token).decimals() + 6;
    }

    function approve(address spender, uint256 amount) external guarded returns (bool) {
        require(msg.sender != address(0), ERC20InvalidApprover(msg.sender));
        require(spender != address(0), ERC20InvalidSpender(spender));
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external guarded returns (bool) {
        move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external guarded returns (bool) {
        spend(from, amount);
        move(from, to, amount);
        return true;
    }

    function spend(address owner, uint256 amount) private {
        uint256 permitted = allowance[owner][msg.sender];
        if (permitted != type(uint256).max) {
            require(permitted >= amount, ERC20InsufficientAllowance(msg.sender, permitted, amount));
            allowance[owner][msg.sender] = permitted - amount;
        }
    }

    function debit(address owner, uint256 amount) private {
        uint256 held = balanceOf[owner];
        require(held >= amount, ERC20InsufficientBalance(owner, held, amount));
        balanceOf[owner] = held - amount;
    }

    function move(address from, address to, uint256 amount) private {
        require(from != address(0), ERC20InvalidSender(from));
        require(to != address(0), ERC20InvalidReceiver(to));
        debit(from, amount);
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }

    function convertToShares(uint256 assets) public view returns (uint256) {
        return Math.mulDiv(assets, totalSupply + VIRTUAL_SHARES, totalAssets + 1);
    }

    function convertToAssets(uint256 shares) public view returns (uint256) {
        return Math.mulDiv(shares, totalAssets + 1, totalSupply + VIRTUAL_SHARES);
    }

    function previewDeposit(uint256 assets) external view returns (uint256) {
        return convertToShares(assets);
    }

    function previewRedeem(uint256 shares) external view returns (uint256) {
        return convertToAssets(shares);
    }

    function previewMint(uint256 shares) public view returns (uint256) {
        return Math.mulDiv(shares, totalAssets + 1, totalSupply + VIRTUAL_SHARES, Math.Rounding.Ceil);
    }

    function previewWithdraw(uint256 assets) public view returns (uint256) {
        return Math.mulDiv(assets, totalSupply + VIRTUAL_SHARES, totalAssets + 1, Math.Rounding.Ceil);
    }

    function maxDeposit(address receiver) external view returns (uint256) {
        return maxMint(receiver) == 0 ? 0 : CAP - totalAssets;
    }

    function maxMint(address receiver) public view returns (uint256) {
        uint256 shares = convertToShares(CAP - totalAssets);
        return receiver == address(0) ? 0 : shares;
    }

    function maxRedeem(address owner) external view returns (uint256) {
        return balanceOf[owner];
    }

    function maxWithdraw(address owner) external view returns (uint256) {
        return convertToAssets(balanceOf[owner]);
    }

    function credit(uint256 assets) private {
        uint256 next = totalAssets + assets;
        require(next <= CAP, CapacityExceeded());
        totalAssets = next;
    }

    function donate(uint256 assets) external guarded {
        credit(assets);
        collect(asset, assets);
        emit Donated(msg.sender, assets);
    }

    function enter(uint256 assets, uint256 shares, address receiver) private {
        require(assets == 0 || shares > 0, ZeroShares());
        credit(assets);
        require(receiver != address(0), ERC20InvalidReceiver(receiver));
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
        collect(asset, assets);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function exit(uint256 assets, uint256 shares, address receiver, address owner) private {
        if (msg.sender != owner) spend(owner, shares);
        require(owner != address(0), ERC20InvalidSender(owner));
        debit(owner, shares);
        totalSupply -= shares;
        emit Transfer(owner, address(0), shares);
        totalAssets -= assets;
        pay(asset, receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function deposit(uint256 assets, address receiver) external guarded returns (uint256 shares) {
        shares = convertToShares(assets);
        enter(assets, shares, receiver);
    }

    function mint(uint256 shares, address receiver) external guarded returns (uint256 assets) {
        assets = previewMint(shares);
        enter(assets, shares, receiver);
    }

    function withdraw(uint256 assets, address receiver, address owner) external guarded returns (uint256 shares) {
        shares = previewWithdraw(assets);
        exit(assets, shares, receiver, owner);
    }

    function redeem(uint256 shares, address receiver, address owner) external guarded returns (uint256 assets) {
        assets = convertToAssets(shares);
        exit(assets, shares, receiver, owner);
    }
}
