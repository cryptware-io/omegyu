# Resource certificates

[Equation](Equation.lean) states the general result for successfully
compiled code. [Input](Input.lean) and [Domain](Domain.lean) describe
admissible inputs. [Symbolic](Symbolic.lean) and [Formula](Formula.lean)
represent variable costs. [Certify](Certify.lean) and [Frozen](Frozen.lean)
connect estimates to user declarations.

[Endpoint](Endpoint.lean) and [Network](Network.lean) describe linked
calls. Preserve the destination, selector, call convention and funding
assumptions when substituting a callee bound. Keep an unknown child's cost
explicit unless a cap or another certificate bounds it. Read the
[resource guide](../../../../docs/resources.md) for units, examples and
the distinction between a ceiling and a measured transaction fee.
