import SigabaNeoStd.Lattices.GPU.Circuit.Reduction
import SigabaNeoStd.Lattices.GPU.Run.ModDownRun
import SigabaNeoStd.Lattices.GPU.Run.Decode2Run

/-! # Two-limb RNS conversions

The modular inverses are static parameters. The carry from adding the rounding
bias and the tie on the high limb in decoding are explicit gates.
-/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed.Unsigned (Word Flag U64 Context)
open PtxSym

variable {C : Context}

def inverse (a q : ℕ) : UInt64 := UInt64.ofNat (Nat.gcdA a q % (q : ℤ) |>.toNat)

def down (p : RnsModDownParam) (a b : U64 C) : U64 C :=
  let v := Word.lit (inverse p.t p.M)
  let lo := b.mul v
  let sum := lo.add (.lit (UInt64.ofNat (p.M / 2)))
  let hi := (b.high v).add (bit (sum.lt lo))
  let u := normalize (modNormParams p.M) hi sum
  a.share u fun z w =>
    let h := Word.lit (UInt64.ofNat (p.M / 2))
    let m := modNormParams p.qk
    let d := Word.choose (le h w) (w.sub h) (h.sub w)
    let t := mulMod m (rem m d) (.lit (UInt64.ofNat p.t))
    let adj := Word.choose (le h w) (subMod (UInt64.ofNat p.qk) z t)
      (addMod (UInt64.ofNat p.qk) t z)
    mulMod m adj (.lit (inverse p.M p.qk))

def downWord (p : RnsModDownParam) (a b : UInt64) : UInt64 :=
  let u := modNormParams p.M
  let v := modNormParams p.qk
  rawModDownWord (UInt64.ofNat p.qk) (UInt64.ofNat p.t) (inverse p.t p.M) (inverse p.M p.qk)
    (UInt64.ofNat (p.M / 2)) u.pow2s u.s u.d u.v v.pow2s v.s v.d v.v a b

set_option maxHeartbeats 1800000 in
theorem down_value (p : RnsModDownParam) (a b : U64 C) (x : C.Input) :
    (down p a b).value x = downWord p (a.value x) (b.value x) := by
  simp only [down, Word.value_share, Word.value_first, Word.value_second, Word.value_choose,
    Word.value_add, Word.value_sub, Word.value_mul, Word.value_high, Word.value_lit,
    Word.value_lt, test_le, value_bit, normalize_value, rem_value, addMod_value, subMod_value,
    mulMod_value, decide_eq_true_eq, hi64, downWord, rawModDownWord]

def modDown (p : RnsModDownParam) (h : rnsModDownLimbFits p) :=
  binaryCircuit ⟨"RnsModDownLimb", by decide⟩ h.1 h.1 h.1 fun a b k => down p (a k) (b k)

def modDownGPU (p : RnsModDownParam) (h : rnsModDownLimbFits p) :=
  let u := modNormParams p.M
  let v := modNormParams p.qk
  binaryKernel h.1 h.1 h.1 rnsModDownLimbArt
    [UInt64.ofNat p.N, UInt64.ofNat p.qk, UInt64.ofNat p.M, UInt64.ofNat p.t, inverse p.t p.M,
      inverse p.M p.qk, UInt64.ofNat (p.M / 2), u.pow2s, u.s, u.d, u.v, v.pow2s, v.s, v.d, v.v]
    fun a b k => downWord p (a k) (b k)

set_option maxHeartbeats 1800000 in
theorem modDown_correct (p : RnsModDownParam) (h : rnsModDownLimbFits p) :
    (modDownGPU p h).Correct (modDown p h) := by
  unfold modDownGPU modDown
  dsimp only
  have hn := h.2.1
  refine binary_correct rnsModDownLimb_ptx_decoded (by simp; omega)
    (rnsModDownLimb_ptx_terminates p h) ?_
  exact fun a b x k _ => down_value p (a k) (b k) x

def decode (p : RnsDecode2Param) (a b : U64 C) : U64 C :=
  let m := modNormParams p.q1
  let diff := subMod (UInt64.ofNat p.q1) b (rem m a)
  let k := mulMod m diff (.lit (inverse p.q0 p.q1))
  a.share k fun u j =>
    let t := UInt64.ofNat p.t
    let v := modNormParams p.t
    let first := mulMod v (rem v j) (.lit (UInt64.ofNat (p.q0 % p.t)))
    let w := addMod t first (rem v u)
    let half := Word.lit (UInt64.ofNat (p.q1 / 2))
    let nonneg := (j.lt half).or ((j.eq half).and ((u.add u).lt (.lit (UInt64.ofNat p.q0))))
    let c := Word.choose nonneg w (subMod t w (.lit (UInt64.ofNat ((p.q0 * p.q1) % p.t))))
    mulMod v c (.lit (UInt64.ofNat p.scale))

def decodeWord (p : RnsDecode2Param) (a b : UInt64) : UInt64 :=
  let u := modNormParams p.q1
  let v := modNormParams p.t
  rawDecode2Word (UInt64.ofNat p.q0) (UInt64.ofNat p.q1) (UInt64.ofNat p.t)
    (UInt64.ofNat p.scale) (inverse p.q0 p.q1) (UInt64.ofNat (p.q0 % p.t))
    (UInt64.ofNat ((p.q0 * p.q1) % p.t)) (UInt64.ofNat (p.q1 / 2))
    u.pow2s u.s u.d u.v v.pow2s v.s v.d v.v a b

set_option maxHeartbeats 1800000 in
theorem decode_value (p : RnsDecode2Param) (a b : U64 C) (x : C.Input) :
    (decode p a b).value x = decodeWord p (a.value x) (b.value x) := by
  simp only [decode, Word.value_share, Word.value_first, Word.value_second, Word.value_choose,
    Word.value_add, Word.value_lit, Flag.test_or, Flag.test_and, Word.value_lt, Word.value_eq,
    rem_value, addMod_value, subMod_value, mulMod_value, decodeWord, rawDecode2Word]

def decodeTwoLimbs (p : RnsDecode2Param) (h : rnsDecode2LimbFits p) :=
  binaryCircuit ⟨"RnsDecodeTwoLimbs", by decide⟩ h.1 h.1 h.1 fun a b k => decode p (a k) (b k)

def decodeTwoLimbsGPU (p : RnsDecode2Param) (h : rnsDecode2LimbFits p) :=
  let u := modNormParams p.q1
  let v := modNormParams p.t
  binaryKernel h.1 h.1 h.1 rnsDecode2LimbArt
    [UInt64.ofNat p.N, UInt64.ofNat p.q0, UInt64.ofNat p.q1, UInt64.ofNat p.t,
      UInt64.ofNat p.scale, inverse p.q0 p.q1, UInt64.ofNat (p.q0 % p.t),
      UInt64.ofNat ((p.q0 * p.q1) % p.t), UInt64.ofNat (p.q1 / 2),
      u.pow2s, u.s, u.d, u.v, v.pow2s, v.s, v.d, v.v] fun a b k => decodeWord p (a k) (b k)

set_option maxHeartbeats 1800000 in
theorem decodeTwoLimbs_correct (p : RnsDecode2Param) (h : rnsDecode2LimbFits p) :
    (decodeTwoLimbsGPU p h).Correct (decodeTwoLimbs p h) := by
  unfold decodeTwoLimbsGPU decodeTwoLimbs
  dsimp only
  have hn := h.2.1
  refine binary_correct rnsDecode2Limb_ptx_decoded (by simp; omega)
    (rnsDecode2Limb_ptx_terminates p h) ?_
  exact fun a b x k _ => decode_value p (a k) (b k) x

end SigabaNeo.Lattices.GPU.Rns
