import Omegyu.Std.ERC.Vault

namespace Tests.Vault

open Omegyu Omegyu.Std

set_option maxHeartbeats 2000000 in
/-- Keep the same constructor and methods to measure the cost of the guard. -/
def unlocked : Contract :=
  (Std.Vault.module Std.Vault.virtual).deployed "Vault" Std.Vault.init

end Tests.Vault
