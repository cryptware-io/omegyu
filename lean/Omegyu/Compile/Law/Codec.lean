import Omegyu.Compile.Law.Codec.Payload
import Omegyu.Compile.Law.Codec.Returned
import Omegyu.Compile.Law.Codec.Serial
import Omegyu.Compile.Law.Codec.ComponentBase
import Omegyu.Compile.Law.Codec.DecodeMemory

/-!
# Laws of the ABI codec

The code `Compile/Codec.lean` builds to read ABI-encoded values, proved
against `Values.read`, and to return them, against `Values.encode`.

* `Codec.string_does` proves the checks and result for one string in
  calldata or memory, including padding and the next tail offset.
* `Codec.decodeOk` (`Codec/All.lean`): `Setting.DecodeOk` for any list of
  argument types. Recursion over the types supplies every `ComponentLaw`,
  stated against where the payload holds a value as the codec checks it
  (`Lay`, `Codec/Lay.lean`); `componentLaw_static` and `componentLaw_text`
  (`Codec/ComponentBase.lean`) are the laws of static types and byte
  strings. `lay_unique` proves uniqueness for a count limit below 2^256.
  `read_lay` relates the layout to `Values.read`. Tuples, fixed arrays and
  sums use these proofs for their components. `componentLaw_array`
  checks the count and runs the static copy or dynamic loop proof.
* `Payload.padding_does` and `Payload.span_does` cover both sources. A
  padding load only needs the bytes it checks to be within the payload.
  The span may be borrowed from the input buffer or freshly allocated.
* `Codec.decode_memory` proves agreement with `Values.read` for any list
  of types in an allocated input buffer above guarded cells.
  `Codec.componentsOk_memory` covers the separate static constructor
  path that uses scratch memory at address zero.
* `Codec.putLaw` and `Codec.membersPutLaw` (`Codec/PutDynamic.lean`) prove the
  component and tuple writers for all types. `PutItems` covers the loop
  for nested dynamic arrays. The laws assume the output fits and the
  inputs lie above any guarded cells and below the output buffer.
* `Codec.serialLaw` proves the two hash input formats for all represented
  values. The writer needs space above the heap, preserves memory outside
  its output, and passes the exact end address to its consumer.
* `Codec.encode_does` proves the complete encoder writes `Values.encode`
  and passes its byte length, given those bounds and exact leaf counts.
* `Codec.encoded_does` proves the exact bytes at the consumer, with
  or without a selector, using scratch space or fresh memory.
  `Codec.returned_ok` applies it to both static and dynamic results.
* `Codec.decode_does`, `components_does`, `component_does`
  (`Codec/Static.lean`): what the code does for any source (`Model`), in
  terms of `Does`; `decode_refused`: types the codec does not take are not
  compiled.
* `Codec.valid` (`Codec/Valid.lean`): the checks the code makes of the
  words of a static value hold exactly when they encode a value.

The mutations each proof rejects are recorded in the header of its file.
-/
