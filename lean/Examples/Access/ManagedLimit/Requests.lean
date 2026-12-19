import Examples.Access.ManagedLimit

/-! # Public requests and managed updates

Anyone can suggest a change. Only the managed setter can change the
stored limit. See `Requests.Laws` for the installed routes and their laws.

On local Prague Anvil with the test manager this installed 929 bytes
for 282,251 gas. Two requests cost 22,701 gas each. Two authorized
changes cost 48,556 and 31,456 gas.
-/

namespace Examples.ManagedLimit.Requests

open Omegyu Omegyu.Dsl Omegyu.Std

structure IRequests where
  requestLimit (value : U256) : Call Unit
  deriving Interface

inductive Event where
  | LimitRequested (requester : Indexed Address) (value : U256)
  deriving Events

def impl : IRequests.Impl where
  requestLimit value := Event.emit (.LimitRequested caller value)

/-- The limit and its requests under a manager. Requests stay public. -/
def requests : Part [Address] Unit :=
  AccessManaged.managed (ManagedLimit.impl.module ++ impl.module).behind {
    restricted := [ILimit.setLimit.sig]
    publicWrites := [IRequests.requestLimit.sig] }

def contract : Contract := requests.deployed "LimitRequests"

def certified := certify_equations contract [
  .method ILimit.limit.sig (.total 2_300),
  .method IRequests.requestLimit.sig (.total 1_600),
  .method ILimit.setLimit.sig (.memory { fixed := 35_668, rate := 9, stack := 17 }) ]

end Examples.ManagedLimit.Requests
