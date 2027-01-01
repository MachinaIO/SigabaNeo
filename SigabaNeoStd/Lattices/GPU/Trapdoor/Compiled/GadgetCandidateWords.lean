import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateWords

/-!
# Word arithmetic of the compiled gadget candidates

The low sixteen bits of the first word select a geometric bucket.
The offset comes from the following bits or from a second word when
the bucket is wider than 21 bits. The upper 26 bits of the first word
are always the prefix. The value register holds the candidate around
the corrected signed center, with zero for a missing bucket.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source)
open White.Candidate (bucketOf prefixOf bucketOf_sentinel scan scan_some left left_eq)

/-! ## The fields of the tape word -/

/-- The offset inside a bucket of `2^k` points. -/
def offsetOf (k w e : ℕ) : Fin (2^k) :=
  ⟨(if 2^21 < 2^k then e else w/2^17) % 2^k,Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- The integer proposed by a tape word around the centre `m`. A word
without a bucket proposes nothing. -/
def pointOf (k : ℕ) (m : ℤ) (w e : ℕ) : Option ℤ :=
  (bucket (White.Candidate.bitsOf w)).map fun b => candidate m (2^k) b (w.testBit 16) (offsetOf k w e)

/-- The value register after the block. A word without a bucket leaves the
value `u` that the sentinel path stores or keeps. -/
def valueOf (k u : ℕ) (m : ℤ) (w e : ℕ) : ℕ := (pointOf k m w e).elim u (Lachesis.ofInt 64)

theorem pointOf_none {k : ℕ} {m : ℤ} {w e : ℕ} :
    pointOf k m w e = none ↔ bucketOf w = 16 := by
  rw [bucketOf_sentinel]
  unfold pointOf
  cases bucket (White.Candidate.bitsOf w) <;> simp

theorem valueOf_sentinel {k u : ℕ} {m : ℤ} {w e : ℕ} (far : bucketOf w = 16) :
    valueOf k u m w e = u := by
  unfold valueOf
  rw [pointOf_none.mpr far]
  rfl

theorem valueOf_point {k u : ℕ} {m z : ℤ} {w e : ℕ} (hit : pointOf k m w e = some z) :
    valueOf k u m w e = Lachesis.ofInt 64 z := by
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
theorem decoded (hh : h = 2^k) (m : ℤ) (v : ℕ) :
    let x := decode h (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    pointOf k m r.val extra.val = (bucket x.1).map (fun i => candidate m h i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) := by
  subst hh
  have off : (decode (2^k) (r,extra,a,b,d)).2.2.1 = offsetOf k r.val extra.val := rfl
  have pre : (highBits (decode (2^k) (r,extra,a,b,d)).2.2.2).val = r.val/2^38 :=
    decode_prefix r extra a b d
  refine ⟨rfl,?_,?_⟩
  · change _ = (bucket (White.Candidate.bitsOf r.val)).map _
    rw [off]
    rfl
  · change _ = (bucket (White.Candidate.bitsOf r.val)).elim v _
    rw [pre]
    rfl

end Tape

/-! ## The instructions -/

def pickWide (k : ℕ) := if 2^21 < 2^k then 1 else 0

def off (k w e : ℕ) : ℕ :=
  (AluOp.and 64).apply
    [AluOp.selp.apply [e,(AluOp.shr 64 false).apply [w,17],pickWide k],2^k-1]

def multiple (k w : ℕ) : ℕ :=
  (AluOp.mulLo 64).apply [2^k,(AluOp.cvt 64 32 false).apply [scan w]]

def mag (k w e : ℕ) : ℕ := (AluOp.add 64).apply [off k w e,multiple k w]

def signed (k w e : ℕ) : ℕ :=
  AluOp.selp.apply [(AluOp.neg 64).apply [mag k w e],(AluOp.add 64).apply [mag k w e,1],left w]

def placed (k w e c : ℕ) : ℕ := (AluOp.add 64).apply [signed k w e,c]

theorem off_eq {k w e : ℕ} (hw : w < 2^64) (he : e < 2^64) :
    off k w e = (offsetOf k w e).val := by
  unfold off offsetOf pickWide
  split
  · change (e &&& (2^k-1)) % 2^64 = e % 2^k
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt he)]
  · change ((w % 2^64) >>> 17 &&& (2^k-1)) % 2^64 = w/2^17 % 2^k
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans_lt hw)

theorem mag_bound {k : ℕ} (hk : k ≤ 34) (b : Fin 16) (o : Fin (2^k)) :
    b.val*2^k + o.val < 2^38 := by
  have hb := b.isLt
  have ho := o.isLt
  have top : 2^k ≤ 2^34 := Nat.pow_le_pow_right (by decide) hk
  have : b.val*2^k ≤ 15*2^k := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mag_eq {k w e : ℕ} {b : Fin 16} (hk : k ≤ 34) (hw : w < 2^64) (he : e < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) :
    mag k w e = b.val*2^k + (offsetOf k w e).val := by
  have hb := b.isLt
  have bound := mag_bound hk b (offsetOf k w e)
  unfold mag multiple
  rw [scan_some some,off_eq hw he,show (AluOp.cvt 64 32 false).apply [b.val] = b.val from by
    change b.val % 2^32 % 2^64 = _
    omega]
  change ((offsetOf k w e).val + 2^k * b.val % 2^64) % 2^64 = _
  rw [Nat.mul_comm (2^k)]
  omega

/-- The signed register is the candidate centred at zero, in two's complement. -/
theorem signed_eq {k w e : ℕ} {b : Fin 16} (hk : k ≤ 34) (hw : w < 2^64) (he : e < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) :
    signed k w e = Lachesis.ofInt 64 (candidate 0 (2^k) b (w.testBit 16) (offsetOf k w e)) := by
  have lt := mag_bound hk b (offsetOf k w e)
  unfold signed
  rw [left_eq,mag_eq hk hw he some]
  unfold candidate
  generalize b.val*2^k + (offsetOf k w e).val = n at lt ⊢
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
theorem placed_eq {k w e : ℕ} {b : Fin 16} (hk : k ≤ 34) (hw : w < 2^64) (he : e < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) (m : ℤ) :
    placed k w e (Lachesis.ofInt 64 m) =
      Lachesis.ofInt 64 (candidate m (2^k) b (w.testBit 16) (offsetOf k w e)) := by
  unfold placed
  rw [signed_eq hk hw he some,add_ofInt,← candidate_center]

theorem valueOf_none {k u w e : ℕ} (m : ℤ) (none : bucket (White.Candidate.bitsOf w) = none) :
    valueOf k u m w e = u := by
  unfold valueOf pointOf
  rw [none]
  rfl

theorem valueOf_some {k u w e : ℕ} {b : Fin 16} (hk : k ≤ 34) (hw : w < 2^64) (he : e < 2^64)
    (some : bucket (White.Candidate.bitsOf w) = some b) (m : ℤ) :
    valueOf k u m w e = placed k w e (Lachesis.ofInt 64 m) := by
  rw [placed_eq hk hw he some]
  unfold valueOf pointOf
  rw [some]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
