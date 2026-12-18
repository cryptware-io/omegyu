import Omegyu.Dsl.Deriving.Handlers

/-!
# Deriving values, storage, events and errors

Install the derives before deriving storage for Lean's own products.
This uses the same field projections and layout as a user record.
-/

deriving instance Omegyu.Storable for Prod
