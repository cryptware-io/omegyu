import Omegyu.Dsl.Deriving.Interface

/-!
# ERC wire declarations

A fragment has a typed handle and a typed implementation. A schema
assembles its full surface, including inherited methods, events and
errors. A view uses STATICCALL even when Solidity declares it pure.
Independent dynamic return values need a flat ABI tuple, which the
single-result DSL cannot yet receive.
-/

namespace Omegyu.Std.ERC

structure FlatFunction where
  name : String
  inputs : List Ty
  outputs : List Ty
  mode : Mutability

def FlatFunction.selector (f : FlatFunction) : U256 :=
  Omegyu.selector f.name f.inputs

structure Schema where
  name : String
  methods : Interface := []
  events : List EventDecl := []
  errors : List ErrorDecl := []
  flat : List FlatFunction := []
  pureMethods : Interface := []
  distinct : methods.Distinct := by
    derived first
      | decide
      | refuse "Two methods of this schema have the same name and parameters, so one \
          selector would name both. Give each method its own."

end Omegyu.Std.ERC
