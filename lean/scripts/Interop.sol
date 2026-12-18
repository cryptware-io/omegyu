// SPDX-License-Identifier: GPL-3.0-only
// The Solidity side of scripts/interop.sh: a greeter the guest book of
// Tests/Interop.lean calls, and a visitor that calls the guest book; an echo
// the sums contract of Tests/Sum.lean calls, and a chooser that calls it.
pragma solidity ^0.8.20;

interface IGuestbook {
    struct Entry {
        address visitor;
        string greeting;
        uint256 count;
    }

    event Signed(address indexed visitor, string greeting);

    function sign(string calldata name) external;
    function last() external view returns (string memory);
    function visits(string calldata name) external view returns (uint256);
    function greetings(string[] calldata names) external returns (string[] memory);
    function stamp(Entry calldata entry) external returns (Entry memory);
    function pair(string[2] calldata names) external returns (string[2] memory);
}

contract Greeter {
    function greet(string calldata who) external pure returns (string memory) {
        return string.concat("hello, ", who);
    }

    function greetMany(string[] calldata names) external pure returns (string[] memory out) {
        out = new string[](names.length);
        for (uint256 i = 0; i < names.length; i++) out[i] = string.concat("hello, ", names[i]);
    }

    function greetEntry(IGuestbook.Entry calldata e)
        external
        pure
        returns (IGuestbook.Entry memory)
    {
        return IGuestbook.Entry(e.visitor, string.concat("hello, ", e.greeting), e.count + 1);
    }

    function greetPair(string[2] calldata names) external pure returns (string[2] memory out) {
        for (uint256 i = 0; i < 2; i++) out[i] = string.concat("hello, ", names[i]);
    }
}

contract Visitor {
    error Mismatch(string got, string expected);

    /// Signs the book, then reads back what it kept.  Solidity's decoder
    /// reads the strings the book returns.
    function visit(IGuestbook book, string calldata name) external returns (uint256) {
        uint256 before = book.visits(name);
        book.sign(name);
        string memory got = book.last();
        string memory expected = string.concat("hello, ", name);
        if (keccak256(bytes(got)) != keccak256(bytes(expected))) revert Mismatch(got, expected);
        uint256 count = book.visits(name);
        require(count == before + 1, "the visit was not counted");
        return count;
    }

    /// Sends the book an array of strings, which it passes to the greeter,
    /// and reads the array it passes back.
    function visitAll(IGuestbook book, string[] calldata names) external returns (uint256) {
        string[] memory got = book.greetings(names);
        require(got.length == names.length, "not a greeting for each name");
        for (uint256 i = 0; i < names.length; i++) {
            string memory expected = string.concat("hello, ", names[i]);
            if (keccak256(bytes(got[i])) != keccak256(bytes(expected))) {
                revert Mismatch(got[i], expected);
            }
        }
        return got.length;
    }

    /// Sends the book a struct, which it passes to the greeter, and reads
    /// the struct it passes back.
    function visitEntry(IGuestbook book, string calldata name) external returns (uint256) {
        IGuestbook.Entry memory got = book.stamp(IGuestbook.Entry(msg.sender, name, 7));
        string memory expected = string.concat("hello, ", name);
        if (keccak256(bytes(got.greeting)) != keccak256(bytes(expected))) {
            revert Mismatch(got.greeting, expected);
        }
        require(got.visitor == msg.sender && got.count == 8, "the entry was not stamped");
        return got.count;
    }

    /// Sends the book a fixed array of strings and reads the one it passes
    /// back.
    function visitPair(IGuestbook book, string[2] calldata names) external returns (uint256) {
        string[2] memory got = book.pair(names);
        for (uint256 i = 0; i < 2; i++) {
            string memory expected = string.concat("hello, ", names[i]);
            if (keccak256(bytes(got[i])) != keccak256(bytes(expected))) {
                revert Mismatch(got[i], expected);
            }
        }
        return 2;
    }
}

/// The sums of Tests/Sum.lean as Solidity declares them: an enum, and for a
/// sum whose alternatives have words, a struct of its tag and of them.
interface ISums {
    enum Side { Buy, Sell, Hold, Skip }

    struct Order {
        uint256 price;
        uint256 amount;
    }

    struct Filled {
        Order order;
        uint256 time;
    }

    /// pending (tag 0), filled (tag 1) or cancelled (tag 2); the
    /// alternatives not held are zero.
    struct Status {
        uint8 tag;
        Filled filled;
        string cancelled;
    }

    struct Rect {
        uint256 width;
        uint64 height;
    }

    /// point (tag 0), circle (tag 1) or rect (tag 2).
    struct Figure {
        uint8 tag;
        uint256 circle;
        Rect rect;
    }

    function flip(Side side) external returns (Side);
    function side(Side side) external returns (Side);
    function status(Status calldata status) external returns (Status memory);
    function standing(Status calldata status) external view returns (uint256);
    function fill(Order calldata order, uint256 time) external returns (Status memory);
}

/// What the sums contract calls, as `honest` of Tests/Sum.lean answers; and
/// an enum and a sum passed through, to compare what passing costs.
contract Echo {
    function echo(ISums.Status calldata s) external pure returns (ISums.Status memory out) {
        out = s;
        if (s.tag == 1) out.filled.time = s.filled.time + 1;
    }

    function echoFigure(ISums.Figure calldata f) external pure returns (ISums.Figure memory) {
        return f;
    }

    function side(ISums.Side s) external pure returns (ISums.Side) {
        return s;
    }

    function status(ISums.Status calldata s) external pure returns (ISums.Status memory) {
        return s;
    }
}

/// The gas a call uses, as its caller sees it: the call's own cost and the
/// callee's execution, without the transaction's intrinsic gas.
contract Meter {
    function measure(address target, bytes calldata data) external returns (uint256 used) {
        uint256 before = gasleft();
        (bool ok,) = target.call(data);
        used = before - gasleft();
        require(ok, "the call failed");
    }
}

/// Calls the sums contract with an enum and a struct, and reads what it
/// returns with Solidity's decoder.
contract Chooser {
    function choose(ISums sums) external returns (uint256) {
        require(sums.flip(ISums.Side.Hold) == ISums.Side.Skip, "flip");
        ISums.Status memory s = sums.fill(ISums.Order(5, 6), 7);
        require(s.tag == 1 && s.filled.order.price == 5 && s.filled.order.amount == 6, "fill");
        require(s.filled.time == 7 && bytes(s.cancelled).length == 0, "fill");
        require(sums.standing(s) == 12, "standing");
        ISums.Status memory c = ISums.Status(2, ISums.Filled(ISums.Order(0, 0), 0), "no");
        require(sums.standing(c) == 1, "cancelled");
        ISums.Status memory back = sums.status(c);
        require(back.tag == 2 && keccak256(bytes(back.cancelled)) == keccak256("no"), "status");
        return 1;
    }
}

/// The events of the topics contract of Tests/Topics.lean, with indexed
/// strings, arrays and structs, which solc hashes in place.
contract Topics {
    struct Note {
        uint256 id;
        string text;
    }

    event Named(string indexed name, uint256 n);
    event Listed(uint256[] indexed xs, uint256 n);
    event Noted(Note indexed note, uint256 n);
    event Texts(string[] indexed texts);
    event Rows(uint256[][] indexed rows);

    function named(string calldata name, uint256 n) external {
        emit Named(name, n);
    }

    function listed(uint256[] calldata xs, uint256 n) external {
        emit Listed(xs, n);
    }

    function noted(Note calldata note, uint256 n) external {
        emit Noted(note, n);
    }

    function texts(string[] calldata xs) external {
        emit Texts(xs);
    }

    function rows(uint256[][] calldata xs) external {
        emit Rows(xs);
    }
}
