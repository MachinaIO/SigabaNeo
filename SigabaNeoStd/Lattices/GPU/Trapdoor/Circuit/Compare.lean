import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Operands
import SigabaNeoStd.Circuit.Unsigned.Lookup

/-!
# Three-way comparison on the leading 26 random bits

The two-bit reply distinguishes refusal, acceptance and a request for
the remaining random bits. Only the four bucket bits select the shift
of the prefix endpoints. Both endpoints use the very same prefix.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

open Double
open SigabaNeo.Fixed.Unsigned (Word Context U64)

set_option exponentiation.threshold 2400

variable {C : Context} {r : C.Input} {bucket : U64 C} {i : ℕ}
  {v : Word C 26} {p : PrefixBits} {lo hi : ℝ} {a : Pair C}

def code : Option Bool → BitVec 2
  | some false => 0
  | some true => 1
  | none => 2

def edge (bucket : U64 C) (v : Word C 26) (inc : ℕ) : Value C :=
  let w := (v.slice 0 1152).add (.constant 1152 inc)
  Word.muxTree 4 bucket fun b ↦ w.shiftLeft (576-(26+b))

theorem edge_eq (hb : (bucket.bits r).toNat = i) (hi : i < 16) (hp : (v.bits r).toNat = p.val)
    {inc : ℕ} (hc : inc ≤ 1) :
    Has r (edge bucket v inc) (((p.val:ℝ)+inc) / 2^(26+i)) := by
  have hn : (bucket.value r).toNat % 2^4 = i := by
    change (bucket.bits r).toNat % 2^4 = i
    rw [hb]
    exact Nat.mod_eq_of_lt hi
  have hl : p.val + inc < 2^27 := by have := p.isLt; omega
  have hm : (p.val+inc) * 2^(576-(26+i)) < 2^1152 := by
    refine (Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < 2^(576-(26+i)))).trans ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Has, edge, Word.bits_muxTree, hn, shift_nat, Word.bits_add, BitVec.toNat_add,
    slice_nat, hp, pow_zero, Nat.div_one, Word.bits_constant, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p.val < 2^1152), Nat.mod_eq_of_lt (by omega : inc < 2^1152),
    Nat.mod_eq_of_lt (hl.trans (by decide : 2^27 < 2^1152)), Nat.mod_eq_of_lt hm,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (by omega)]
  ring

def compareCore (a : Pair C) (b : U64 C) (v : Word C 26) : Word C 2 :=
  let t := expNet a
  let cap : Value C := .constant _ (64 * 2^576)
  let no := Word.constant 2 0
  let yes := Word.constant 2 1
  let more := Word.constant 2 2
  Word.choose (a.1.lt cap)
    (Word.choose (a.2.lt cap)
      (Word.choose ((edge b v 0).lt t.2)
        (Word.choose ((edge b v 1).lt t.1) yes more) no)
      (Word.choose (v.eq (.constant 26 0)) more no)) no

theorem compareCore_eq (hp : Tracks r a (lo,hi)) (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ hi) (hb : (bucket.bits r).toNat = i) (hi' : i < 16)
    (hv : (v.bits r).toNat = p.val) :
    (compareCore a bucket v).bits r = code ((bounds lo hi).test i p) := by
  have cap : Has r (.constant 1152 (64*2^576)) 64 := by norm_num [Has]
  have zero : (v.eq (.constant 26 0)).test r = true ↔ p.val = 0 := by
    simp only [Word.test_eq, Word.bits_constant, decide_eq_true_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.zero_mod, hv]
  simp only [compareCore, Word.bits_choose, hp.1.lt cap, hp.2.lt cap, zero, bounds, FilterData.test,
    show i ≠ 16 from hi'.ne, false_or, Word.bits_constant]
  by_cases l : lo < 64
  · rw [ite_eq_left l, ite_eq_right (not_le.mpr l)]
    by_cases u : hi < 64
    · simp only [u, not_le.mpr u, ↓reduceIte]
      have e := expNet_eq hp hl hh hle u.le
      simp only [(edge_eq hb hi' hv (by decide : 0 ≤ 1)).lt e.2,
        (edge_eq hb hi' hv (by decide : 1 ≤ 1)).lt e.1,
        Nat.cast_zero, Nat.cast_one, add_zero, div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(26+i))]
      by_cases he : (p.val:ℝ) < (expBounds lo hi).2 * 2^(26+i)
      · simp only [he, not_le.mpr he, ↓reduceIte]
        by_cases ht : (p.val:ℝ) + 1 < (expBounds lo hi).1 * 2^(26+i) <;>
          simp only [ht, ↓reduceIte] <;> rfl
      · simp only [he, not_lt.mp he, ↓reduceIte]
        rfl
    · simp only [u, not_lt.mp u, ↓reduceIte]
      split <;> rfl
  · rw [ite_eq_right l, ite_eq_left (not_lt.mp l)]
    rfl

def compare (a : Pair C) (b : U64 C) (v : Word C 26) : Word C 2 :=
  a.1.shareThree a.2 (b.cat v) fun l u w ↦ compareCore (l,u) (w.slice 26 64) (w.slice 0 26)

theorem compare_eq (hp : Tracks r a (lo,hi)) (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ hi) (hb : (bucket.bits r).toNat = i) (hi' : i < 16)
    (hv : (v.bits r).toNat = p.val) :
    (compare a bucket v).bits r = code ((bounds lo hi).test i p) := by
  unfold compare
  apply Word.shareThree_eq
  intro D s l u w h₁ h₂ hw
  refine compareCore_eq ⟨hp.1.copy h₁,hp.2.copy h₂⟩ hl hh hle ?_ hi' ?_
  · rw [Word.bits_slice, hw, Word.bits_cat, BitVec.extractLsb'_append_eq_left, hb]
  · rw [Word.bits_slice, hw, Word.bits_cat, BitVec.extractLsb'_append_eq_right, hv]

theorem source_eq {s c : ℝ} {h : ℕ} (f : Geometric.Source s c h) (z : ℤ)
    (hp : Tracks r a ((f.data z).lo, (f.data z).hi))
    (hb : (bucket.bits r).toNat = i) (hi' : i < 16) (hv : (v.bits r).toNat = p.val) :
    (compare a bucket v).bits r = code ((f.data z).test i p) := by
  have hw := (f.arg z).enclosure (f.valid z)
  have e := source_separated f z
  rw [compare_eq hp e.1 e.2 (hw.lower.2.trans hw.upper.1) hb hi' hv]
  unfold Geometric.Source.data
  generalize f.arg z = t
  cases t <;> rfl

theorem quick_eq {l h : Word C 256} {x : Decision.Bounds}
    (hl : (l.bits r).toNat = x.lo) (hh : (h.bits r).toNat = x.hi)
    (hu : x.hi / 2^192 + 1 < 2^64) (he : Decision.value x.lo ≤ Decision.value x.hi)
    (hv : (v.bits r).toNat = p.val) :
    (compare (endpoints l h) (.lit 0) v).bits r = code (PTX.quick x p) := by
  have hw : x.lo < 2^256 := hl ▸ (l.bits r).isLt
  rw [PTX.quick, PTX.decision x he hw hu]
  have e := endpoints_separated x
  exact compare_eq (endpoints_eq hl hh hu) e.1 e.2
    ((Decision.lo_le x.lo).trans (he.trans (Decision.le_hi x.hi))) (by simp [Word.lit])
    (by decide : 0 < 16) hv

end SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary
