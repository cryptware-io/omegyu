# Compiler and artifacts

Call [Compile.compile](Contract.lean) on an assembled contract. It returns
an error or the creation code and runtime information. Use
[Compile.writeArtifacts](Export.lean) to serialize a set of compiled
artifacts. [ABI](Abi.lean) and [storage layout](StorageLayout.lean) own
the corresponding JSON formats.

| Stage | Entry point |
| --- | --- |
| Translate typed operations to word operations | [Lower](Lower.lean) |
| Transform intermediate code | [IR passes](../Ir/README.md) |
| Generate instructions and resolve program layout | [Emit](Emit.lean) and [Assembly](Assembly.lean) |
| Derive execution bounds | [Resources](Resources/README.md) |
| Relate emitted code to source behavior | [Soundness](Law/Sound.lean) and [history](Law/Sound/History.lean) |
| Choose observations and model outside activity | [Installed transitions](Law/Sound/Transitions.lean) |
| Follow registered contracts through deployment and calls | [Launch](Law/Sound/Launch.lean) and [network invariants](Law/Sound/Protocol.lean) |
| Prove a property after every settlement | [Account invariants](Law/Sound/Invariant.lean) |

Review the [compiler guarantees](../../../docs/architecture.md) before
changing a stage. Keep the corresponding simulation, resource analysis
and rejection cases in sync. Exercise the exporter with
[Tests.Export](../../Tests/Export.lean).
