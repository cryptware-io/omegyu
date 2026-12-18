#!/usr/bin/env bash
# Runs compiled code beside contracts solc compiled, on anvil.  The guest book
# of Tests/Interop.lean has the ABI solc gives the Solidity IGuestbook; it
# calls a Solidity greeter with a string, a struct and
# a fixed array of strings and reads what it answers, and a Solidity visitor
# calls the guest book through a Solidity interface and decodes what it
# returns.  The sums contract of Tests/Sum.lean takes and returns a Solidity
# enum and the struct form of a sum, to and from Solidity both ways.
#
#   lake exe artifacts out && scripts/interop.sh out
#
# Needs anvil, cast, solc and jq on PATH.  Starts its own node and stops it.
set -euo pipefail

artifacts=${1:?usage: interop.sh <directory written by the artifacts executable>}
here=$(cd "$(dirname "$0")" && pwd)
port=${INTEROP_PORT:-8598}
rpc=http://127.0.0.1:$port
# Use the unlocked sender on this disposable node only.
me=0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266

built=$(mktemp -d)
timeout 180s anvil --host 127.0.0.1 --hardfork prague --port "$port" --silent &
node=$!
trap 'kill $node 2>/dev/null; rm -rf "$built"' EXIT
for _ in $(seq 50); do
  kill -0 "$node" || exit 1
  cast block-number --rpc-url "$rpc" >/dev/null 2>&1 && break
  sleep 0.1
done
kill -0 "$node"

solc --optimize --bin --abi -o "$built" "$here/Interop.sol" >/dev/null

create() {
  cast send --rpc-url "$rpc" --unlocked --from "$me" --json --create "$1" |
    jq -r 'if .status == "0x1" then .contractAddress else error("creation reverted") end'
}
send() {
  cast send --rpc-url "$rpc" --unlocked --from "$me" --json "$@" |
    jq -r 'if .status == "0x1" then .gasUsed else error("reverted") end' | xargs printf '%d\n'
}
ask() { cast call --rpc-url "$rpc" "$@"; }
same() {
  if [ "$2" != "$3" ]; then echo "FAIL $1: got '$2', expected '$3'"; exit 1; fi
  echo "ok   $1"
}

# The book's methods and events, from its interface structure, are those of
# the Solidity interface: names, types, mutability; solc's internal types aside.
surface='[.[] | select(.type == "function" or .type == "event")
  | walk(if type == "object" then del(.internalType) else . end)] | sort_by(.type, .name)'
same "the book's ABI is the Solidity IGuestbook's" \
  "$(jq -cS "$surface" "$built/IGuestbook.abi")" \
  "$(jq -cS ".abi | $surface" "$artifacts/Guestbook.json")"

greeter=$(create "0x$(cat "$built/Greeter.bin")")
visitor=$(create "0x$(cat "$built/Visitor.bin")")
book=$(create "$(jq -r .bytecode "$artifacts/Guestbook.json")$(cast abi-encode 'c(address)' "$greeter" | cut -c3-)")

long=$(printf 'y%.0s' $(seq 70))
for name in Ada "" "$long" Ada; do
  # A transaction straight to the book, which calls the Solidity greeter.
  send "$book" 'sign(string)' "$name" >/dev/null
  same "the book keeps the Solidity greeter's answer to a name of ${#name} bytes" \
    "$(ask "$book" 'last()(string)')" "\"hello, $name\""
done
same "the book counted two visits" "$(ask "$book" 'visits(string)(uint256)' Ada)" 2

# The Solidity visitor calls the book, which calls the Solidity greeter.
for name in Grace "$long"; do
  gas=$(send "$visitor" 'visit(address,string)' "$book" "$name")
  echo "ok   a Solidity contract signs with a name of ${#name} bytes and reads it back ($gas gas)"
done

# Arrays of strings: Solidity to the book, the book to the Solidity greeter,
# and back through both.
same "the book passes an array of strings to the Solidity greeter and back" \
  "$(ask "$book" 'greetings(string[])(string[])' "[Ada,$long]")" "[\"hello, Ada\", \"hello, $long\"]"
gas=$(send "$visitor" 'visitAll(address,string[])' "$book" "[Ada,$long,Grace]")
echo "ok   a Solidity contract sends three names and reads three greetings back ($gas gas)"
send "$visitor" 'visitAll(address,string[])' "$book" "[]" >/dev/null
echo "ok   and none"
# A struct and a fixed array of strings: cast to the book, the book to the
# Solidity greeter, and back; then the Solidity visitor to the book.
same "the book passes a struct to the Solidity greeter and back" \
  "$(ask "$book" 'stamp((address,string,uint256))((address,string,uint256))' "($me,$long,7)")" \
  "($me, \"hello, $long\", 8)"
same "the book passes a fixed array of strings to the Solidity greeter and back" \
  "$(ask "$book" 'pair(string[2])(string[2])' "[Ada,$long]")" "[\"hello, Ada\", \"hello, $long\"]"
gas=$(send "$visitor" 'visitEntry(address,string)' "$book" Grace)
echo "ok   a Solidity contract sends a struct and reads the struct back ($gas gas)"
gas=$(send "$visitor" 'visitPair(address,string[2])' "$book" "[Ada,$long]")
echo "ok   a Solidity contract sends a fixed array and reads the fixed array back ($gas gas)"
same "the event carries the greeting" \
  "$(cast logs --rpc-url "$rpc" --address "$book" --json 'Signed(address indexed,string)' |
     jq -r '.[0].data' | xargs cast abi-decode --input 'f(string)')" '"hello, Ada"'

# Sums: a Solidity enum is a uint8, a sum with words the struct of its tag
# and its alternatives.
sums=$(create "$(jq -r .bytecode "$artifacts/Sums.json")")
echo=$(create "0x$(cat "$built/Echo.bin")")
chooser=$(create "0x$(cat "$built/Chooser.bin")")
status='(uint8,((uint256,uint256),uint256),string)'
figure='(uint8,uint256,(uint256,uint64))'
same "an enum to the sums contract and back" "$(ask "$sums" 'flip(uint8)(uint8)' 2)" 3
if ask "$sums" 'flip(uint8)(uint8)' 4 >/dev/null 2>&1; then
  echo "FAIL an enum's tag past the last was taken"; exit 1
fi
echo "ok   an enum's tag past the last is refused"
same "a sum in Solidity's encoding, read" \
  "$(ask "$sums" "standing($status)(uint256)" '(1,((5,6),7),"")')" 12
if ask "$sums" "standing($status)(uint256)" '(0,((5,6),7),"")' >/dev/null 2>&1; then
  echo "FAIL a sum beside an alternative that is not zero was taken"; exit 1
fi
echo "ok   a sum beside an alternative that is not zero is refused"
same "the sums contract passes a sum to the Solidity echo and back" \
  "$(ask "$sums" "relay(address,$status)($status)" "$echo" '(1,((5,6),7),"")')" \
  '(1, ((5, 6), 8), "")'
same "and a cancelled one" \
  "$(ask "$sums" "relay(address,$status)($status)" "$echo" '(2,((0,0),0),"no")')" \
  '(2, ((0, 0), 0), "no")'
same "a static sum to the Solidity echo and back" \
  "$(ask "$sums" "relayFigure(address,$figure)($figure)" "$echo" '(2,0,(3,4))')" \
  '(2, 0, (3, 4))'
gas=$(send "$chooser" 'choose(address)' "$sums")
echo "ok   a Solidity contract passes an enum and a sum and reads them back ($gas gas)"
# What a call costs its caller, the cold call included and the
# transaction's intrinsic gas not: a case analysis of four alternatives
# against passing the enum through, and passing an enum and a sum through
# here and in Solidity.  (A transaction this small pays the floor price of
# its call data, which hides its execution.)
meter=$(create "0x$(cat "$built/Meter.bin")")
used() {
  local target=$1; shift
  ask "$meter" 'measure(address,bytes)(uint256)' "$target" "$(cast calldata "$@")" | cut -d' ' -f1
}
for k in 0 1 2 3; do
  echo "gas  flip($k) $(used "$sums" 'flip(uint8)' $k), side($k) $(used "$sums" 'side(uint8)' $k)"
done
echo "gas  an enum through: here $(used "$sums" 'side(uint8)' 2)," \
  "Solidity $(used "$echo" 'side(uint8)' 2)"
echo "gas  a filled order through: here $(used "$sums" "status($status)" '(1,((5,6),7),"")')," \
  "Solidity $(used "$echo" "status($status)" '(1,((5,6),7),"")')"
echo "gas  a cancelled one: here $(used "$sums" "status($status)" '(2,((0,0),0),"no")')," \
  "Solidity $(used "$echo" "status($status)" '(2,((0,0),0),"no")')"

# Indexed parameters: the topics contract of Tests/Topics.lean and the
# Solidity Topics emit the same events from the same arguments; the topics
# of an indexed string, array and struct, hashed in place, are the same.
topics=$(create "$(jq -r .bytecode "$artifacts/Topics.json")")
solTopics=$(create "0x$(cat "$built/Topics.bin")")
emitted() {
  cast send --rpc-url "$rpc" --unlocked --from "$me" --json "$@" |
    jq -c 'if .status == "0x1" then [.logs[0].topics, .logs[0].data] else error("reverted") end'
}
both() {
  local what=$1; shift
  same "$what: topics and data as Solidity's" "$(emitted "$topics" "$@")" \
    "$(emitted "$solTopics" "$@")"
}
both "an indexed short string" 'named(string,uint256)' Ada 7
both "an indexed long string" 'named(string,uint256)' "$long" 7
both "an indexed empty string" 'named(string,uint256)' "" 7
both "an indexed array" 'listed(uint256[],uint256)' "[1,2,3]" 7
both "an indexed empty array" 'listed(uint256[],uint256)' "[]" 7
both "an indexed struct with a string" 'noted((uint256,string),uint256)' "(5,$long)" 7
both "an indexed array of strings" 'texts(string[])' "[Ada,\"\",$long]"
both "an indexed array of arrays" 'rows(uint256[][])' "[[1,2],[],[3]]"
echo "all interop checks passed"
