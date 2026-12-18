import Omegyu.Compile.Assembly.Law.Chain
import Omegyu.Compile.Contract
import Omegyu.Compile.Emit.Law.Chain
import Omegyu.Logic.Wire

/-!
# From intermediate code to the machine, for what `compile` returns

`compile_inv` takes apart what `compile` returns: for each part, the code
`lowered` returns, the assembly `emittedChecked` returns for it, and the
bytes `assembled` makes of it.  `emitted_ends` joins the emitter's theorem
(`Emit.emittedChecked_sound`) to the optimiser of assembly and the
assembler (`Assembly.chain`): the machine's run of a message whose code
starts with the bytes ends as `Emit.Ends` says. For plain deployment,
`deployed_eq` identifies the runtime prefix after the constructor.

Omitting the suffix from the size check or adding one byte to the size
passed to `creation` broke `compile_inv`. The unchanged control passed.
-/

namespace Omegyu.Compile

variable {backend : Target}

open Omegyu.Evm (Instr Block Message Result execute assembleChecked_ok)

/-- The bytes after some bytes. -/
theorem extract_after (a r : ByteArray) : (a ++ r).extract a.size (a ++ r).size = r := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.extract_append,
    ByteArray.size_append]
  have : a.size = a.data.size := rfl
  rw [this, Array.extract_empty_of_size_le_start (Nat.le_refl _), Nat.sub_self,
    Nat.add_sub_cancel_left, Array.empty_append]
  exact Array.extract_size

/-- The bytes after some bytes, read as far as they go. -/
theorem slice_after (a b : ByteArray) : ByteArray.slicePadded (a ++ b) a.size b.size = b := by
  apply ByteArray.ext
  apply Array.ext'
  rw [toList_slicePadded, ByteArray.toList_data_append]
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [Array.length_toList]
    simp at h2
    simp [Array.getElem?_eq_getElem h2]

/-- What `emittedChecked` returns: the counter's cell after the scratch
memory, the size of the runtime code it was given, and a verdict that
accepts. -/
theorem emittedChecked_inv {program : Ir.Code} {scratch runtimeSize : Nat}
    {code : Array Instr} {cert : Emit.Check.Certificate}
    (h : Emit.emittedChecked program scratch runtimeSize = .ok (code, cert)) :
    cert.frame = 32 * ((scratch + 31) / 32) ∧ cert.runtimeSize = runtimeSize ∧
      Emit.Check.verdict program code cert = .ok () := by
  unfold Emit.emittedChecked at h
  obtain ⟨g, _, h⟩ := Emit.Check.bind_eq_ok h
  dsimp only at h
  split at h
  · rename_i verdicted
    cases h
    exact ⟨rfl, rfl, verdicted⟩
  · cases h

/-- The heap of emitted code starts past its scratch memory and the
counter's word, below `2 ^ 64`. -/
theorem emittedChecked_heap {program : Ir.Code} {scratch runtimeSize : Nat}
    {code : Array Instr} {cert : Emit.Check.Certificate}
    (h : Emit.emittedChecked program scratch runtimeSize = .ok (code, cert)) :
    scratch ≤ cert.frame ∧ cert.frame + 32 ≤ cert.heapBase ∧ cert.heapBase < 2 ^ 64 := by
  obtain ⟨frame, _, verdicted⟩ := emittedChecked_inv h
  obtain ⟨_, _, room, low, _⟩ := Emit.Check.verdict_inv verdicted
  refine ⟨?_, room, low⟩
  rw [frame]
  omega

theorem link_headers {C : Contract} {image : ByteArray} {share : Bool} {out : Compiled backend}
    (h : link C image share backend = .ok out) :
    Hash.Separates keccakWords (Slot.Window.footprint C.layout.headers) C.layout := by
  apply Layout.headers_separate
  cases ok : C.layout.checkedHeaders
  · unfold link at h
    dsimp only at h
    rw [ok] at h
    cases h
  · rfl

theorem link_inv {C : Contract} {image : ByteArray} {share : Bool} {out : Compiled backend}
    (h : link C image share backend = .ok out) :
    out.runtime = image ∧
    ∃ program scratch code cert ctor,
      lowered (slots C) (creation C out.runtime.size) share backend = .ok (program, scratch) ∧
        Emit.emittedChecked program scratch out.runtime.size = .ok (code, cert) ∧
        assembled code backend = .ok ctor ∧ out.creation = ctor ++ out.runtime ∧
        out.runtime.size + 32 * C.ctorResult.size ≤ 24576 := by
  unfold link at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i fits
  obtain ⟨⟨program', scratch'⟩, hl', h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨⟨code', cert'⟩, he', h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨ctor, ha', h⟩ := Emit.Check.bind_eq_ok h
  cases h
  exact ⟨rfl, program', scratch', code', cert', ctor, hl', he', ha', rfl, Nat.le_of_not_lt fits⟩

/-- What `compile` returns, part by part. -/
theorem compile_inv {C : Contract} {share : Bool} {out : Compiled backend}
    (h : compile C share backend = .ok out) :
    (∃ program scratch code cert,
      lowered (slots C) (runtime C) share backend = .ok (program, scratch) ∧
        Emit.emittedChecked program scratch = .ok (code, cert) ∧
        assembled code backend = .ok out.runtime) ∧
    ∃ program scratch code cert ctor,
      lowered (slots C) (creation C out.runtime.size) share backend = .ok (program, scratch) ∧
        Emit.emittedChecked program scratch out.runtime.size = .ok (code, cert) ∧
        assembled code backend = .ok ctor ∧ out.creation = ctor ++ out.runtime ∧
        out.runtime.size + 32 * C.ctorResult.size ≤ 24576 := by
  unfold compile at h
  obtain ⟨⟨program, scratch⟩, hl, h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨⟨code, cert⟩, he, h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨runtimeCode, ha, h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨same, rest⟩ := link_inv h
  exact ⟨⟨program, scratch, code, cert, hl, he, same.symm ▸ ha⟩, rest⟩

theorem compiled_link {C : Contract} {share : Bool} {out : Compiled backend}
    (h : compile C share backend = .ok out) : link C out.runtime share backend = .ok out := by
  unfold compile at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Emit.Check.bind_eq_ok h
  obtain ⟨image, _, h⟩ := Emit.Check.bind_eq_ok h
  rw [(link_inv h).1]
  exact h

/-- Every instruction boundary in an executable prefix has the
semantics required by the assembly proofs, even with an arbitrary
suffix in the message. -/
def Compatible (fork : Evm.Fork) (bytes : ByteArray) : Prop :=
  ∀ i, let pc := Evm.Asm.walkFrom bytes 0 i
    pc < bytes.size → CompatibleAt fork bytes pc

/-- All target and reference jump decisions within the executable
prefix agree. This includes positions inside push immediates.
The suffix itself can contain instructions unavailable on the target. -/
theorem Compatible.jumpdests {fork : Evm.Fork} {bytes : ByteArray} (ok : Compatible fork bytes)
    (rest : ByteArray) {p : Nat} (inside : p < bytes.size) :
    (Evm.jumpdests (bytes ++ rest) fork.isa.decode).getD p false =
      (Evm.jumpdests (bytes ++ rest)).getD p false := by
  symm
  apply Evm.jumpdests_congr _ inside
  intro q h lt
  obtain ⟨i, rfl⟩ := Evm.Asm.prefix_boundary h lt
  let f : Evm.Frame := { (default : Evm.Frame) with
    msg := { (default : Message) with code := bytes ++ rest }
    pc := Evm.Asm.walkFrom bytes 0 i }
  exact ((ok i lt) f rest rfl rfl).1.symm

theorem assembled_ok {code : Array Instr} {bytes : ByteArray}
    (h : assembled code backend = .ok bytes) :
    Evm.decodesBack (Assembly.optimiseChecked code backend.fork) bytes ∧
      Compatible backend.fork bytes := by
  unfold assembled at h
  obtain ⟨_, back, valid⟩ := assembleChecked_ok h
  exact ⟨back, fun i inside => backend.sound _ _ (valid i inside)⟩

/-- Constructor and runtime are checked separately. Executing either
prefix may append data without changing its instruction semantics. -/
theorem compiled_compatible {C : Contract} {share : Bool} {out : Compiled backend}
    (h : compile C share backend = .ok out) :
    Compatible backend.fork out.runtime ∧
      ∃ ctor, out.creation = ctor ++ out.runtime ∧ Compatible backend.fork ctor := by
  obtain ⟨⟨_, _, _, _, _, _, run⟩, _, _, _, _, ctor, _, _, init, split, _⟩ := compile_inv h
  exact ⟨(assembled_ok run).2, ctor, split, (assembled_ok init).2⟩

/-- Bytes `assembled` makes of `emittedChecked`'s code run on the machine,
for any number of steps, as the intermediate code does or exhaust. -/
theorem emitted_frame {depth : Nat} {program : Ir.Code} {scratch runtimeSize : Nat} {code : Array Instr}
    {cert : Emit.Check.Certificate} {bytes rest : ByteArray}
    (emitted : Emit.emittedChecked program scratch runtimeSize = .ok (code, cert))
    (asm : assembled code backend = .ok bytes) {block : Block} {msg : Message} {world : Evm.World}
    {c : Ir.Context} {m : Ir.Machine} (loaded : msg.code = bytes ++ rest)
    (start : Emit.Start cert bytes.size block msg world c m)
    (calls : program.calls = true → Emit.CallsAgree c block msg depth)
    (avoids : Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m) (fuel : Nat)
    (limits : Evm.Limits := .machine) :
    Emit.Ends msg.self msg.static world (Emit.deployedBytes cert bytes.size msg)
      (program.run c {} m) (Evm.Frame.run limits fuel depth world (.enter block msg world)) := by
  have back := (assembled_ok asm).1
  have sound := Emit.emittedChecked_sound emitted
  rcases Assembly.chain (depth := depth) back loaded _ (fun _ ends => Emit.ends_not_underflow ends)
      (fun fuel => by
        obtain ⟨r, runs, ends⟩ := sound bytes.size fuel depth block msg world c m start calls
          avoids
        exact ⟨r, runs, .inr ends⟩) fuel limits with ex | ends
  · exact .inl ex
  · exact ends

/-- Transaction entry loads the same frame at depth zero. -/
theorem emitted_ends {program : Ir.Code} {scratch runtimeSize : Nat} {code : Array Instr}
    {cert : Emit.Check.Certificate} {bytes rest : ByteArray}
    (emitted : Emit.emittedChecked program scratch runtimeSize = .ok (code, cert))
    (asm : assembled code backend = .ok bytes) {block : Block} {msg : Message} {world : Evm.World}
    {c : Ir.Context} {m : Ir.Machine} (loaded : msg.code = bytes ++ rest)
    (nonempty : msg.code.size ≠ 0) (start : Emit.Start cert bytes.size block msg world c m)
    (calls : program.calls = true → Emit.CallsAgree c block msg 0)
    (avoids : Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m) (fuel : Nat)
    (limits : Evm.Limits := .machine) :
    Emit.Ends msg.self msg.static world (Emit.deployedBytes cert bytes.size msg)
      (program.run c {} m) (execute fuel block msg world limits) := by
  rw [execute, ite_eq_right nonempty]
  exact emitted_frame emitted asm loaded start calls avoids fuel limits

/-- The bytes a constructor deploys: those after its own, as many as the
runtime code has. -/
theorem deployed_eq {cert : Emit.Check.Certificate} {ctor runtime args : ByteArray}
    {msg : Message} (code : msg.code = ctor ++ runtime ++ args)
    (size : cert.runtimeSize = runtime.size) (short : ctor.size < 2 ^ 256) :
    Emit.deployedBytes cert ctor.size msg = runtime := by
  unfold Emit.deployedBytes
  rw [code, size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short,
    Evm.slicePadded_append (by simp [ByteArray.size_append]), slice_after]

end Omegyu.Compile
