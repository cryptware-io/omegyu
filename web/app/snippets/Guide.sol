// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.33;

interface ICounter {
    function count() external view returns (uint256);
    function increment() external;
}

contract Counter is ICounter {
    uint256 private value;

    function count() external view returns (uint256) {
        return value;
    }

    function increment() external {
        value += 1;
    }
}

contract CounterTest {
    function testCount() external {
        Counter counter = new Counter();
        assert(counter.count() == 0);
        counter.increment();
        assert(counter.count() == 1);
    }
}

// A flat representation of a voting seat.
// The caller supplies the fields for both alternatives.
enum Kind { Signer, Committee }

struct Member {
    Kind kind;
    address account;     // Only a signer needs this.
    uint256 committeeId; // Only a committee needs this.
    uint8 weight;
}
