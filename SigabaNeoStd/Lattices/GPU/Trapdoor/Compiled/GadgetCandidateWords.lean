import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateWords

/-!
# Word arithmetic of the compiled gadget candidates

`GadgetStream::sample` in `cuda/gaussian.cuh` inlines
`candidate(first, floor, h, extra)` twice in `gadget_kernel`, once with a
bucket of `2^3` points and once with a bucket of `2^2` points. Both copies
share the leading-bit scan of the low sixteen bits, the side bit 16 and the
prefix `r >> 38` with the white candidate, so this file reuses `scan`,
`far`, `left`, `pre`, `bucketOf` and `prefixOf` of `WhiteCandidateWords`.
It adds the offset of `k` bits above bit 17, the bit-field insertion at
position `k` and the 64-bit addition of an arbitrary centre.

The centre is any integer `m`, held in its register as `ofInt 64 m`. The
result register holds `ofInt 64` of the mathematical candidate, so the
addition wraps exactly as `int64_t` does and no bound on `m` is needed.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source)
open White.Candidate (bucketOf prefixOf bucketOf_sentinel scan scan_some left left_eq
  testBit_ofBits)

/-! ## The fields of the tape word -/

/-- The offset inside a bucket of `2^k` points. -/
def offsetOf (k w : ℕ) : Fin (2^k) := ⟨w/2^17 % 2^k,Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- The integer proposed by a tape word around the centre `m`. A word
without a bucket proposes nothing. -/
def pointOf (k : ℕ) (m : ℤ) (w : ℕ) : Option ℤ :=
  (bucket (White.Candidate.bitsOf w)).map fun b => candidate m (2^k) b (w.testBit 16) (offsetOf k w)

/-- The value register after the block. A word without a bucket leaves the
value `u` that the sentinel path stores or keeps. -/
def valueOf (k u : ℕ) (m : ℤ) (w : ℕ) : ℕ := (pointOf k m w).elim u (Lachesis.ofInt 64)

theorem pointOf_none {k : ℕ} {m : ℤ} {w : ℕ} :
    pointOf k m w = none ↔ bucketOf w = 16 := by
  rw [bucketOf_sentinel]
  unfold pointOf
  cases bucket (White.Candidate.bitsOf w) <;> simp

theorem valueOf_sentinel {k u : ℕ} {m : ℤ} {w : ℕ} (far : bucketOf w = 16) :
    valueOf k u m w = u := by
  unfold valueOf
  rw [pointOf_none.mpr far]
  rfl

theorem valueOf_point {k u : ℕ} {m z : ℤ} {w : ℕ} (hit : pointOf k m w = some z) :
    valueOf k u m w = Lachesis.ofInt 64 z := by
  unfold valueOf
  rw [hit]
  rfl

/-- The candidate is the centre plus the candidate around zero. -/
theorem candidate_center (m : ℤ) (h : ℕ) (b : Fin 16) (right : Bool) (o : Fin h) :
    candidate m h b right o = candidate 0 h b right o + m := by
  unfold candidate
  split <;> omega

/-! ## The tape definitions -/

section Tape

variable {h k : ℕ} [NeZero h] (r extra a b d : Word64)

/-- The three candidate fields are the bucket, the candidate around `m` and
the 26-bit comparison prefix of the decoded proposal words. -/
theorem decoded (hh : h = 2^k) (hk : k ≤ 21) (m : ℤ) (v : ℕ) :
    let x := decode h (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    pointOf k m r.val = (bucket x.1).map (fun i => candidate m h i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) := by
  subst hh
  have off : (decode (2^k) (r,extra,a,b,d)).2.2.1 = offsetOf k r.val :=
    Fin.ext (decode_offset_small r extra a b d (Nat.pow_le_pow_right (by decide) hk))
  have pre : (highBits (decode (2^k) (r,extra,a,b,d)).2.2.2).val = r.val/2^38 :=
    decode_prefix r extra a b d
  refine ⟨rfl,?_,?_⟩
  · change _ = (bucket (White.Candidate.bitsOf r.val)).map _
    rw [off]
    rfl
  · change _ = (bucket (White.Candidate.bitsOf r.val)).elim v _
    rw [pre]
    rfl

variable {s c : ℝ} (f : Source s c h)

/-- A word without a bucket is rejected without a tie. -/
theorem read_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read f (r,extra,a,b,d) = (none,false) := by
  have e : bucket (decode h (r,extra,a,b,d)).1 = none := bucketOf_sentinel.mp far
  unfold Double.PTX.read
  simp only [e]

/-- Every accepted integer is the compiled candidate around `⌊c⌋`, in a
bucket below 16. -/
theorem read_value (hh : h = 2^k) (hk : k ≤ 21) {z : ℤ}
    (hit : (Double.PTX.read f (r,extra,a,b,d)).1 = some z) :
    pointOf k ⌊c⌋ r.val = some z ∧ bucketOf r.val < 16 := by
  obtain ⟨bk,val,-⟩ := decoded r extra a b d hh hk ⌊c⌋ 0
  rw [bk,val]
  unfold Double.PTX.read at hit
  cases e : bucket (decode h (r,extra,a,b,d)).1 with
  | none =>
    simp only [e] at hit
    exact (Option.some_ne_none _ hit.symm).elim
  | some i =>
    simp only [e] at hit
    refine ⟨?_,i.isLt⟩
    split at hit
    · exact hit
    · exact (Option.some_ne_none _ hit.symm).elim

end Tape

/-! ## The instructions -/

/-- The `k`-bit offset `(r >> 17) & (h - 1)`. -/
def off (k w : ℕ) : ℕ := (AluOp.and 64).apply [(AluOp.shr 64 false).apply [w,17],2^k-1]

/-- The magnitude `b * h + offset`, built by one bit-field insertion. -/
def mag (k w : ℕ) : ℕ :=
  (AluOp.bfi 64).apply [(AluOp.cvt 64 32 false).apply [scan w],off k w,k,32]

/-- The selected signed value around zero. -/
def signed (k w : ℕ) : ℕ :=
  AluOp.selp.apply [(AluOp.neg 64).apply [mag k w],(AluOp.add 64).apply [mag k w,1],left w]

/-- The 64-bit sum of the signed value and the centre register. -/
def placed (k w c : ℕ) : ℕ := (AluOp.add 64).apply [signed k w,c]

theorem off_eq {k w : ℕ} (hw : w < 2^64) : off k w = (offsetOf k w).val := by
  change ((w % 2^64) >>> 17 &&& (2^k-1)) % 2^64 = w/2^17 % 2^k
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans_lt hw)

/-- `bfi.b64 d, a, b, k, 32` puts a 32-bit value above a `k`-bit one. -/
theorem insert_eq {a b k : ℕ} (ha : a < 2^32) (hb : b < 2^k) (hk : k ≤ 32) :
    (AluOp.bfi 64).apply [a,b,k,32] = a*2^k + b := by
  change ofBits 64 (fun i => if k % 256 ≤ i ∧ i < k % 256 + 32 % 256 then
    a.testBit (i - k % 256) else b.testBit i) = _
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ hb,
    Nat.mod_eq_of_lt (show k < 256 by omega),show 32 % 256 = 32 from rfl]
  by_cases lo : i < k
  · rw [ite_eq_right (by omega),ite_eq_left lo,decide_eq_true (show i < 64 by omega),Bool.true_and]
  · rw [ite_eq_right lo]
    by_cases hi : i < k+32
    · rw [ite_eq_left ⟨by omega,hi⟩,decide_eq_true (show i < 64 by omega),Bool.true_and]
    · have big : a.testBit (i-k) = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have small : b.testBit i = false :=
        Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ite_eq_right (by omega),big,small,Bool.and_false]

theorem mag_eq {k w : ℕ} {b : Fin 16} (hk : k ≤ 32) (hw : w < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) :
    mag k w = b.val*2^k + (offsetOf k w).val := by
  have hb := b.isLt
  unfold mag
  rw [scan_some some,off_eq hw,show (AluOp.cvt 64 32 false).apply [b.val] = b.val from by
    change b.val % 2^32 % 2^64 = _
    omega]
  exact insert_eq (by omega) (offsetOf k w).isLt hk

/-- The magnitude of a candidate with a bucket of at most `2^21` points. -/
theorem mag_bound {k : ℕ} (hk : k ≤ 21) (b : Fin 16) (o : Fin (2^k)) :
    b.val*2^k + o.val < 2^25 := by
  have hb := b.isLt
  have ho := o.isLt
  have top : 2^k ≤ 2^21 := Nat.pow_le_pow_right (by decide) hk
  have : b.val*2^k ≤ 15*2^k := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The signed register is the candidate centred at zero, in two's complement. -/
theorem signed_eq {k w : ℕ} {b : Fin 16} (hk : k ≤ 21) (hw : w < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) :
    signed k w = Lachesis.ofInt 64 (candidate 0 (2^k) b (w.testBit 16) (offsetOf k w)) := by
  have lt := mag_bound hk b (offsetOf k w)
  unfold signed
  rw [left_eq,mag_eq (by omega) hw some]
  unfold candidate
  generalize b.val*2^k + (offsetOf k w).val = n at lt ⊢
  cases w.testBit 16
  · simp [AluOp.apply]
  · simp only [AluOp.apply,↓reduceIte]
    unfold Lachesis.ofInt
    omega

/-- A 64-bit addition of two's complement words adds the integers. -/
theorem add_ofInt (x y : ℤ) :
    (AluOp.add 64).apply [Lachesis.ofInt 64 x,Lachesis.ofInt 64 y] = Lachesis.ofInt 64 (x+y) := by
  change (Lachesis.ofInt 64 x + Lachesis.ofInt 64 y) % 2^64 = _
  unfold Lachesis.ofInt
  omega

/-- The value register of a word with a bucket is the candidate around the
centre, for every integer centre. -/
theorem placed_eq {k w : ℕ} {b : Fin 16} (hk : k ≤ 21) (hw : w < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) (m : ℤ) :
    placed k w (Lachesis.ofInt 64 m) =
      Lachesis.ofInt 64 (candidate m (2^k) b (w.testBit 16) (offsetOf k w)) := by
  unfold placed
  rw [signed_eq hk hw some,add_ofInt,← candidate_center]

theorem valueOf_none {k u w : ℕ} (m : ℤ) (none : bucket (White.Candidate.bitsOf w) = none) :
    valueOf k u m w = u := by
  unfold valueOf pointOf
  rw [none]
  rfl

theorem valueOf_some {k u w : ℕ} {b : Fin 16} (hk : k ≤ 21) (hw : w < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) (m : ℤ) :
    valueOf k u m w = placed k w (Lachesis.ofInt 64 m) := by
  rw [placed_eq hk hw some]
  unfold valueOf pointOf
  rw [some]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
