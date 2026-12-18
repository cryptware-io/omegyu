import Examples.Crypto.Verifier.Laws

/-!
# A published snarkjs proof on BLS12-381

The circuit checks c = a · b with public [c, b] and private a = 3.
Source: cardano-scaling/snarkjs-circom-aiken, lib/groth16/verifier.test.ak
at a1f9a315563d926e6215934909c3758b62c366a2. Use this key only for tests.

@noble/curves 1.2.0 decoded the compressed points. Each field element
uses a high 128-bit limb and a low 256-bit limb. The arithmetic assumptions
below record separate G1 sums and Fp12 products, serialized with Fp12.toBytes.
The kernel compares the products. Tests.Verifier runs the compiled verifier
on all three vectors using gnark-crypto independently of those assumptions.
-/

namespace Examples.Verifier.Vectors

open Omegyu Omegyu.Std.Groth16 Omegyu.Std.Precompile.BLS12381

def key : Key .bls12381 2 where
  alpha :=
    ⟨⟨0x12011ac9fc398dc6259628a2a3efc4a4, 0xa6355071b5b548f0f75517dab1d7389f28c1c1c240051c6a6e4d0b6e1342f179⟩,
     ⟨0x15b1c1630d0f8ab2ca90f874e85f6355, 0xb15bf8013e48d2bfcb675a5bd1bda8738945a654180a86730aa7771d0c5336f5⟩⟩
  beta :=
    ⟨⟨⟨0x0f8227a1877f7cd8135c54149110e9c2, 0x306761be260691da3be29e5f62d1238ace706d84c095ecda3329d0278d3f899a⟩,
      ⟨0x11523c8ee0423d33443fd855981ffe06, 0xbbbb51e1ac4d53e18aea9b589043f2cb9ae4f4e7c66440fe0b971d791df6ac09⟩⟩,
     ⟨⟨0x19d07376c82490078b17704c629df068, 0x7caff0ae50b2b16723355b1b6ff4895537855c3304478f7d594f950a231c7681⟩,
      ⟨0x066d051a1073de1abbf1e406f0373831, 0x9c02c22986c4385a0a74d75c57c5a455213b7adf781987512766b22afb757a11⟩⟩⟩
  gamma :=
    ⟨⟨⟨0x024aa2b2f08f0a91260805272dc51051, 0xc6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8⟩,
      ⟨0x13e02b6052719f607dacd3a088274f65, 0x596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩⟩,
     ⟨⟨0x0ce5d527727d6e118cc9cdc6da2e351a, 0xadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801⟩,
      ⟨0x0606c4a02ea734cc32acd2b02bc28b99, 0xcb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩⟩⟩
  delta :=
    ⟨⟨⟨0x024aa2b2f08f0a91260805272dc51051, 0xc6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8⟩,
      ⟨0x13e02b6052719f607dacd3a088274f65, 0x596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩⟩,
     ⟨⟨0x0ce5d527727d6e118cc9cdc6da2e351a, 0xadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801⟩,
      ⟨0x0606c4a02ea734cc32acd2b02bc28b99, 0xcb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩⟩⟩
  offset :=
    ⟨⟨0x000f8a801affb6b97a3f966c060f3f29, 0x8bd3d5e2cae41e4b5c79d48587397a9f1eae2216d80c43367c83e16b3d788d94⟩,
     ⟨0x07926692272381ff0c9169ff6eb7e789, 0x908b04fce4db2bdcb210de395725e5b1f6b785241b4cb06d514a5bab4a20b23b⟩⟩
  coefficients := #v[
    ⟨⟨0x0d1dbe207e054a38ad87b5c5eb81e8df, 0x06f3350223cfd881b5a2ae6ff9c332176795f28410716cbd4c7a45f01218ba20⟩,
     ⟨0x0047d0411f5aa790e0de896edc6c82cc, 0x3ddf876b8d14e3e380a8722942192a14f53c628dc194c29efe916b9a612e8d61⟩⟩,
    ⟨⟨0x0ba23012a138e3908fd74c9e18115f63, 0x367df3702c53a9159beb4fc75912d117deeacf23d1d99a0ba386a64a145062c1⟩,
     ⟨0x16e59d2d8131bfd957b789cbec930e5b, 0x87831d4a376766c1e639029077d778ac305a3d4e6f8293a4927a39f70918471f⟩⟩]

def proof : Proof .bls12381 where
  a :=
    ⟨⟨0x06925e088d4b6bcdc2a2dad53cc05dc3, 0x7ba6ed08140eeed196e7a0159d0e825bda72d8a5f7d71ad113f84282dc44b7e5⟩,
     ⟨0x13ac95950e7360ed8d91e9b49b2b1827, 0xdbe8ec799673dcb6942886d4a73ee55595f41073cec3dfe22069857fd5b15620⟩⟩
  b :=
    ⟨⟨⟨0x175e7816dccd03f2f0347d186194dc6c, 0x1665cb77d70d04924401e7981cf555d9efb50c0707f76f624ffd23f285729525⟩,
      ⟨0x1497dd4078ca764d5c8e7cb87ac04da5, 0x93799383f99f35c2b3d5fc47bf9df5d7a77763f4c952997476a73a8f8ee654ee⟩⟩,
     ⟨⟨0x1677d0a582e38f880bb35bc368c09159, 0x15208cc321b2be540e77a6a0cbcd0295eeb468ebc6e6b4a05dc4646ec4bc5c85⟩,
      ⟨0x0d710c966a91d431c02fddfe9f0af438, 0x69c74047a93493480c87ceb7bdae42c7bc2a81467157229816ed8545f1f6c2b5⟩⟩⟩
  c :=
    ⟨⟨0x01a477da7870c65e6161f72de37f88db, 0x244919b9a97ecd6682d4fcf14a5ec76c748be3e90d054c341e669498a9cecf43⟩,
     ⟨0x105c5552329ad62cb8042ee363ad69fb, 0xcebe29c0be981fd2c76c5f7ad0f3084424ad3d1ba55a0ea5eb7f94912ac46bb7⟩⟩

def tampered : Proof .bls12381 := { proof with a := key.alpha }

abbrev TargetGroup := Vector (BitVec 384) 12

def input : Base :=
    ⟨⟨0x10f12da078993b97de1f0a1295aa5a3f, 0xb5736bb8ecfe2b4e6165f39bf7f01ac9667cdafa88a1b504226cc8cdf9baba26⟩,
     ⟨0x0c33c9d2ace4141a9f6f99dcb0827e85, 0xb1edc61d98a4e5df670c97e1c068f422b482720c8bd3f76135f95a6952919111⟩⟩

def wrongInput : Base :=
    ⟨⟨0x001fbb28faa491e871051dac90d1becf, 0x94c7f82c74af91bafc8bb40f83a704da9a575544f6a5f6b6711f82573af580cf⟩,
     ⟨0x06b315f11d7aaeb0dd56c88fbed18c9f, 0xec46be59b53b455fcc09b911b9cc0d751123c5bdb3e6d92face0941e515f5b54⟩⟩

def product : TargetGroup :=
  #v[
    0x0ba5086c188521871d64046b260472070ed94498e147765d121af1eda8c56a3a39558a17a7914099e26b7257d4d704a8,
    0x0ee43c14386573a0aea3d9a47a5168fa4244d4f75c99a923d7c5c4bb06fd681c6b7ce619fcc3498df3b4905c527fc426,
    0x120d5a774c7ce184f10bcf474bbc7a5ac448364a15d738e2327b2f254929a29f3ed8f1b159fbf94f663d9756101dfd77,
    0x0e0add91bd077da7bf4bb8b742ed87a7b33080380790ca269a69c8d9352ffe7adb505c666b486408d6ec398b7f7b8a22,
    0x1124d81a6126c0a1c7ed8e70c8398ff40e58d6aaad57859228ff4787a8fb3795c4cba9c62ee05926277883063a598169,
    0x0f8dc056bf424d49f55c31e99e24fa46dc5b7c82665d4507a40158aab8801c9b50a778d123664b15c01deadb4a40f420,
    0x092f5b05b055656c9bedc551f387a1269518277d10fc453925fc2a0feeb1ff1bd4f1139b103593d8f75c5e3bef09d736,
    0x13c52479eab10bdb29c422fb80930f30e5c300883af7323fb6f15aa41574ac0d7b7a0b4c445b6c504bcaaa0bcad13155,
    0x0498527418cbbc37f6a6fbd541440f1871c9b4b602ecf914a906bdbf535033250c8a8fb982dd365f63532390751ba82a,
    0x0c730c418bbd31d355f5cac6b7673b04a2f39b11bfc1f5f87a611dd0dea3801697fae54af0ffa97a93490402c6c1cded,
    0x0a414383b8df3b69eb0651c54b1321ef51092022304175ea6d7237171c3348b889ae97debbc87e753c19c2981083d78f,
    0x07a8d1b3ba07bc0bd8674632147aebce8f5fa6652e15ee80025471e9bc7808c0dab8e418ed3f399619e3deddc7213393]

def wrongProduct : TargetGroup :=
  #v[
    0x0444797362db7d5f32c11f9fbc76100ac115fe096525cd281e5e1ebdf2e2a290ad57a623f45016feb726ecaef0e949b0,
    0x0110af0c3286aa399fe64517e2d167debf57203a55cdb66b173430bbf729ce7d025f80eb0ecd3feafbac69edb4d6ec74,
    0x0548ec8bba797049f2ac3ebce4bf3fcd2c7832c40005cc9b96ba716c891503f83ec46339dfd1cadcce6393633fdaa87d,
    0x097fb9600526bdb820e8e30b9a4adae16e70489f3f17f863616665fcfca40de93c13f1e3843b1affb008265779b1c270,
    0x0d8ba5e24954e050e285503d835e7acac62d60fe77b633d25ef184971c68815e533bc17241e2ef13b166f512c256a57d,
    0x0113011a6e55d7590728d7c6f7efdf1bf23665f64f7510acccc6829776f15cd2a358b00b0680adadab03ff9a3410517e,
    0x187689b843054bdd952a508f6c36023e1e8411fbcc1da6ddd88b70967d43c9b32f2ea40cb3121896c9044272ba030a49,
    0x0a53ae5a11469b8d94f160311e674e97f93135514f01d64d528f1aa60876a89134866eb8e5f7e3f7ad8728efbba0d5a0,
    0x058965f5d34a23f7b87abd502f66954541bd1488e1ef886c65d744c79a9f6b6485d0cd24249c9109ab5baa21375bbc72,
    0x146f980fb4c69ad814d2332fe5ddf3230b41f2afaa0ba421950015081af8869c60a9f5fe594271f5e1908cd2f8df6e18,
    0x07111fb4a2544992b825e00bdb663ad2adec0d27be296fd0e41734b8c740f9967b9788a20afe418e52edee169720a0f1,
    0x007709f770b835775cd7d5824eef1d3e519175033472704fc15586a491580a8c333f1df6e3bd70ab8160b2e001c3464d]

def alteredProduct : TargetGroup :=
  #v[
    0x015f8a40ab06f84aa352a28a6b7aeea031c29c114483cc936a9f69f5cd803ce22156edc53f5729f60bffaee381716480,
    0x09355f110da3e5c740b16f45e28e1d2c99e45468bf125c9145dfb0f859236a4991904d82757a1c7476a926f4f249c964,
    0x12c46ca97336d5014c645b65d660330f1f17f205ede0c58d5cc30aceefeaae25537eb3b020904cd871c9e68147576628,
    0x022c86ec8bed8b0b734f1324e29e4fae644c39b3c0540a387ecd884d5500d3cd1c71ded6abcaa951efa8c04af09ceac4,
    0x0cead1d225f56bc2269fa67b0e5ff59b3ba71802d2fa6af765e610dcca81a4462e1843c5f9492df0e150101f224f6827,
    0x0b9aedc95e3853f6cd0c8746359bca6528e4ef4ae7062b1e5208e88b14da62319ed9d06bee2e645e8e8f857586f10025,
    0x14ff81d8cce3a61015c06a7844566ce66f9aa8787d924a4b699dbbcb0d9882a685eca85e704e5476ceffb4d0d9336585,
    0x000f4bb1a52ed9e9dc38f86205e4fc3a45cb4add67a37dc663518c7e591689ddc0f5da328e37b3f268390846f987cdb1,
    0x0b1341aa7027195d74b3a2cd90b69faad7d6cd4359031f7598f200ef8fe73740aa69a5d1d6e2f0206922a9f628e6ba2f,
    0x07b377707836c261a0a45abc1c5c65acb8a143b5aae1ec3e6658daa0b381000174dd8ae153fa83d83e3d2fa522497dc9,
    0x03b8543284de1c402ffb640f5a987b8f6aa821bf984ef1b518919f9f65b5dfb2152ea5f792bfac6ced609dd85ba09d58,
    0x14a8b08498cb46c4400de98c2e8c5e7608636f65c7cc7184659df431de80c99ef70477aaa8d77eecd5758cc32f7582f5]

/-- These are curve arithmetic facts for the published points. They can
be checked without running the verifier or consulting its return value. -/
structure Products (ops : BLS12381.Arithmetic TargetGroup) : Prop where
  original : ops.msm [(key.offset, 1), (key.coefficients[0], 15),
    (key.coefficients[1], 5)] = some input
  changed : ops.msm [(key.offset, 1), (key.coefficients[0], 999),
    (key.coefficients[1], 5)] = some wrongInput
  left : ops.model.product [(proof.a, proof.b)] = some product
  replaced : ops.model.product [(key.alpha, proof.b)] = some alteredProduct
  right : ops.model.product [(key.alpha, key.beta), (input, key.gamma),
    (proof.c, key.delta)] = some product
  other : ops.model.product [(key.alpha, key.beta), (wrongInput, key.gamma),
    (proof.c, key.delta)] = some wrongProduct

variable {ops : BLS12381.Arithmetic TargetGroup} {c : Context} {s : State}

structure Assumptions (c : Context) (s : State) (ops : BLS12381.Arithmetic TargetGroup) : Prop where
  deployed : c.immutables = (Ty.of (Key .bls12381 2)).encode (toVal key)
  curves : BLS12381.Implements ops c s
  products : Products ops

def verifyProof (p : Proof .bls12381) (xs : Vector U256 2) (c : Context) (s : State) :=
  (contract.handler IVerifier.verifyProof.sig).run (toVal p) (toVal xs) c s

/-- The public method accepts the published proof for 15 = 3 · 5. -/
theorem valid (h : Assumptions c s ops) :
    verifyProof proof #v[15, 5] c s = .ok (true, s) := by
  obtain ⟨deployed, curves, facts⟩ := h
  apply verifies key proof #v[15, 5] deployed curves
  rw [equation, guard, ite_eq_left (by decide +kernel), pure_bind]
  have linear : ops.model.linear key.offset
      (key.coefficients.toList.zip (#v[15, 5] : Vector U256 2).toList) = pure input := facts.original
  erw [linear, pure_bind]
  simp [facts.left, facts.right]

/-- Changing the first public signal to 999 invalidates the same proof. -/
theorem wrong_signal (h : Assumptions c s ops) :
    verifyProof proof #v[999, 5] c s = .ok (false, s) := by
  obtain ⟨deployed, curves, facts⟩ := h
  apply verifies key proof #v[999, 5] deployed curves
  rw [equation, guard, ite_eq_left (by decide +kernel), pure_bind]
  have linear : ops.model.linear key.offset
      (key.coefficients.toList.zip (#v[999, 5] : Vector U256 2).toList) = pure wrongInput := facts.changed
  erw [linear, pure_bind]
  simp [facts.left, facts.other]
  decide +kernel

/-- Replacing A with another subgroup point fails even with the right signals. -/
theorem wrong_proof (h : Assumptions c s ops) :
    verifyProof tampered #v[15, 5] c s = .ok (false, s) := by
  obtain ⟨deployed, curves, facts⟩ := h
  apply verifies key tampered #v[15, 5] deployed curves
  rw [equation, guard, ite_eq_left (by decide +kernel), pure_bind]
  have linear : ops.model.linear key.offset
      (key.coefficients.toList.zip (#v[15, 5] : Vector U256 2).toList) = pure input := facts.original
  erw [linear, pure_bind]
  simp [tampered, facts.replaced, facts.right]
  decide +kernel

end Examples.Verifier.Vectors
