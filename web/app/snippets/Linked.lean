import Examples.Assets.Wrapped
import Omegyu.Compile.Resources.Network

open Omegyu

def payments (atAddress : Address) : Except String (Compile.Network .prague) :=
  match Examples.Wrapped.certified with
  | .error reason => .error reason
  | .ok wrapped => .ok (Compile.Network.empty.install atAddress (wrapped.endpoint ()))
