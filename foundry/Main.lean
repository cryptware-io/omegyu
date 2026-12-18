import Counter
import Upgradeable
import Omegyu.Compile.Export

open Omegyu

/-- The proxy links a forwarding runtime. Export its linked image. -/
def main : IO Unit :=
  Compile.writeArtifacts "artifacts" [
    ("Counter", Compile.artifact Counter.contract),
    ("CounterV1", Compile.artifact Examples.Upgradeable.first),
    ("CounterV2", Compile.artifact Examples.Upgradeable.revision.contract),
    ("ERC1967Proxy", Std.ERC1967Proxy.artifact)]
