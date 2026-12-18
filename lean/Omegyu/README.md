# Public Lean library

Use `import Omegyu` for the [public imports](../Omegyu.lean). You can also
import individual modules. The [counter](../../foundry/Counter.lean) uses
only the budget, interface and packing modules. Import
`Omegyu.Compile.Export` to write artifacts.

| Module | Responsibility |
| --- | --- |
| [Data](Data/README.md) | Words, byte order, hex, RLP and shared encodings |
| [Lang](Lang/README.md) | Source types, contracts, storage, effects and execution |
| [Dsl](Dsl/README.md) | Lean notation, derivation and certificate commands |
| [Logic](Logic/README.md) | Reasoning about source executions and installed handlers |
| [Std](Std/README.md) | Reusable contracts, components and their laws |
| [Ir](Ir/README.md) | Intermediate code, optimization and pass proofs |
| [Compile](Compile/README.md) | Lowering, emission, artifacts and correctness theorems |
| [Evm](Evm/README.md) | Machine, assembler, gas schedule and Prague transactions |
| [Crypto](Crypto/README.md) | Hash functions and the curve operation interface |
| [Check](Check/README.md) | Comparisons of concrete source, IR and bytecode executions |

Keep examples and test drivers in the [development package](../README.md).
The default target checks every module under this directory. The optional
[OmegyuNative](../OmegyuNative.lean) target links the [curve provider](../native/README.md).
Use [the architecture guide](../../docs/architecture.md) to trace a claim
across layers.
