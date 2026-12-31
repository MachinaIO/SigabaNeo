import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Mask
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Signed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fields

/-!
# Proposal bits and signed candidates

The least set bit selects a bucket. The sentinel 16 rejects a word
without a set bit. Offsets use the public power of two and the coin
retains exactly the high 26 bits of the proposal.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)

variable {C : Context} {r : C.Input} {n h k : ℕ}

def isSet (a : Word C n) (j : ℕ) : Flag C :=
  (a.slice j 1).eq (.constant 1 1)

theorem isSet_eq (a : Word C n) (j : ℕ) (r : C.Input) :
    (isSet a j).test r = (a.bits r).toNat.testBit j := by
  rw [isSet, Word.test_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide,
    ← BitVec.toNat_inj, slice_nat, Word.bits_constant, BitVec.toNat_ofNat]
  rfl

def firstSet (a : U64 C) : ℕ → U64 C
  | 0 => .constant 64 16
  | k+1 => Word.choose (isSet a (16-(k+1))) (.constant 64 (16-(k+1))) (firstSet a k)

theorem firstSet_eq {a : U64 C} {v : Word64} (ha : (a.bits r).toNat = v.val) :
    ((firstSet a 16).bits r).toNat =
      ((bucket fun i ↦ v.val.testBit i.val).map Fin.val).getD 16 := by
  cases e : bucket (fun i ↦ v.val.testBit i.val) with
  | none =>
    have hn (i : Fin 16) : v.val.testBit i.val = false := by
      unfold bucket at e
      split at e
      · contradiction
      · rename_i he
        exact Bool.eq_false_iff.mpr (fun ht ↦ he ⟨i,ht⟩)
    suffices ∀ k, k ≤ 16 → ((firstSet a k).bits r).toNat = 16 from this 16 le_rfl
    intro k hk
    induction k with
    | zero => rw [firstSet, Word.bits_constant]; rfl
    | succ k ih =>
      rw [firstSet, Word.bits_choose, isSet_eq, ha, hn ⟨16-(k+1), by omega⟩,
        ite_eq_right (by decide), ih (by omega)]
  | some b =>
    obtain ⟨hb,hl⟩ := (bucket_eq_some _ b).mp e
    suffices ∀ k, k ≤ 16 → 16-k ≤ b.val → ((firstSet a k).bits r).toNat = b.val
      from this 16 le_rfl (by omega)
    intro k hk hi
    induction k with
    | zero => omega
    | succ k ih =>
      rw [firstSet, Word.bits_choose, isSet_eq, ha]
      rcases eq_or_lt_of_le hi with he | he
      · rw [he, hb, ite_eq_left rfl, Word.bits_constant, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      · rw [hl ⟨16-(k+1), by omega⟩ he, ite_eq_right (by decide), ih (by omega) (by omega)]

def magnitude (h : ℕ) (a extra b : U64 C) : Word C 128 :=
  let offset := if 2^21 < h then extra.slice 0 h.log2 else a.slice 17 h.log2
  ((b.slice 0 128).shiftLeft h.log2).add (offset.slice 0 128)

theorem magnitude_eq [NeZero h] (hp : ∃ j ≤ 64, h = 2^j)
    {a extra b : U64 C} {v e : Word64} {i : Fin 16}
    (ha : (a.bits r).toNat = v.val) (he : (extra.bits r).toNat = e.val)
    (hb : (b.bits r).toNat = i.val) :
    (magnitude h a extra b).bits r =
      BitVec.ofNat 128 (i.val*h + (if 2^21 < h then e.val else v.val/2^17) % h) := by
  obtain ⟨j,hj,eq⟩ := hp
  have hl : 2^h.log2 = h := by rw [eq, Nat.log2_two_pow]
  have hu : h < 2^128 := by rw [eq]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hu' : i.val * h < 2^128 := by
    have hh : h ≤ 2^64 := eq ▸ Nat.pow_le_pow_right (by decide) hj
    exact (Nat.mul_le_mul i.isLt.le hh).trans_lt (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [magnitude, Word.bits_add, BitVec.toNat_add, shift_nat, slice_nat, hb, pow_zero,
    Nat.div_one, Nat.mod_eq_of_lt (by omega : i.val < 2^128), hl, Nat.mod_eq_of_lt hu',
    slice_nat, pow_zero, Nat.div_one, BitVec.toNat_ofNat]
  split <;> rw [slice_nat, hl, Nat.mod_eq_of_lt ((Nat.mod_lt _ (NeZero.pos h)).trans hu)]
  · rw [he, pow_zero, Nat.div_one]
  · rw [ha]

def proposal (h : ℕ) (m : Word C 128) (a extra b : U64 C) : Word C 128 :=
  let d := magnitude h a extra b
  Word.choose (isSet a 16) ((m.add (.constant 128 1)).add d) (m.sub d)

theorem proposal_eq [NeZero h] (hp : ∃ j ≤ 64, h = 2^j)
    {m : Word C 128} {x : ℤ} {a extra b : U64 C} {v e : Word64} {i : Fin 16}
    (hm : m.bits r = BitVec.ofInt 128 x) (ha : (a.bits r).toNat = v.val)
    (he : (extra.bits r).toNat = e.val) (hb : (b.bits r).toNat = i.val)
    (j k l : Word64) :
    (proposal h m a extra b).bits r = BitVec.ofInt 128
      (candidate x h i (v.val.testBit 16) (decode h (v,e,j,k,l)).2.2.1) := by
  rw [proposal, Word.bits_choose, isSet_eq, ha, candidate, decode_offset]
  split
  · rw [Word.bits_add, Word.bits_add, hm, Word.bits_constant, magnitude_eq hp ha he hb,
      BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_natCast]
    rfl
  · rw [Word.bits_sub, hm, magnitude_eq hp ha he hb, ofInt_sub, BitVec.ofInt_natCast]

def proposalCoin (a j k l : U64 C) : Word C 192 :=
  (((a.slice 38 26).cat (j.slice 26 38)).cat k).cat l

theorem proposalCoin_eq [NeZero h] {a j k l : U64 C} {v x y z : Word64}
    (ha : (a.bits r).toNat = v.val) (hj : (j.bits r).toNat = x.val)
    (hk : (k.bits r).toNat = y.val) (hl : (l.bits r).toNat = z.val) (e : Word64) :
    ((proposalCoin a j k l).bits r).toNat = (decode h (v,e,x,y,z)).2.2.2.val := by
  have hv := v.isLt
  have hx := x.isLt
  simp only [proposalCoin, Word.bits_cat, BitVec.toNat_append_eq_mul_add, slice_nat, ha, hj,
    hk, hl, decode_coin]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
