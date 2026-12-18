# EVM execution

[Machine](Machine.lean) runs bytecode. [Asm](Asm) encodes instructions
and proves decoding properties. [Gas](Gas) handles execution charges and
transaction settlement. [Resource](Resource) contains analyses used by
the compiler.

For Prague, start at [the fork configuration](Prague/Fork.lean). Follow
[pricing](Prague/Price.lean), [precompile behavior](Prague/Precompile.lean)
and [execution](Prague/Execution.lean) to the transaction result. The
[history model](Prague/History.lean) distinguishes the opcode's 256-block
window from the history contract's 8,191-block window.

Keep fork-dependent behavior behind [Fork](Fork). When changing a rule,
check successful and exceptional execution, gas accounting and rollback.
Use a [pinned execution fixture](../../Tests/Execution/README.md) for an
independent comparison. The application supplies the chain context.
