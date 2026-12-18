# Packed storage

Use `deriving Storable` for stored values and `deriving Storage` for
roots. The same placement rules apply to persistent and transient
storage. [ExplicitLayout](../../../Examples/Storage/ExplicitLayout.lean)
combines automatic fields with explicit positions.

[Packing](Packing.lean) exposes the layout machinery. [Generic](Packing/Generic.lean)
and [Layout](Packing/Layout.lean) organize structural derivation.
[Lane](Packing/Lane.lean) describes a field inside a word. A field that
fits in a word never straddles two words. Nested locations are relative
to their enclosing value. [Projection](Packing/Projection.lean) and
[Indexed](Packing/Indexed.lean) carry that information to accessors.

Keep ownership and range checks beside the representation. Use
[packing laws](Packing/Law.lean), [negative layout tests](../../../Tests/Layout.lean)
and [relative position tests](../../../Tests/RelativeLayout.lean) to
check a change. A valid new layout can still interpret old data
differently. For an upgrade, compare both storage layouts.
