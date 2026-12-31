import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Scalar
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Queue
import SigabaNeoStd.Lattices.GPU.Trapdoor.Warp

/-!
# Signals and fixed-width result vectors

The leading flag distinguishes success from exhaustion. Only the
requested coefficients of a successful vector are observable.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {C : Context} {r : C.Input} {m n k t l : ℕ} {α : Type}

theorem low_signed (x : ℤ) (hn : m ≤ n) :
    (BitVec.ofInt n x).extractLsb' 0 m = BitVec.ofInt m x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_ofInt, ← Int.emod_emod_of_dvd x
      (show (↑(2^m : ℕ) : ℤ) ∣ ↑(2^n : ℕ) from Int.natCast_dvd_natCast.mpr
        (pow_dvd_pow 2 hn)), Int.toNat_emod (Int.emod_nonneg _ (by positivity)) (by positivity),
    Int.toNat_natCast]

theorem extract_below {v : BitVec n} {a : BitVec t} {i : ℕ} (h : i+m ≤ n) :
    (a ++ v).extractLsb' i m = v.extractLsb' i m := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, ite_eq_left (by omega : i+j < n)]

theorem append_next (a : BitVec t) (v : BitVec m) (i : ℕ) :
    blockAt m (a ++ v) (i+1) = blockAt m a i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [blockAt, blockAt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', Nat.mul_succ,
    BitVec.getLsbD_append, ite_eq_right (by omega : ¬ m*i + m + j < m),
    show m*i + m + j - m = m*i + j by omega]

def payload (a : Word C 130) := a.slice 0 128

theorem payload_eq {a : Word C 130} {v : Option ℤ × Bool} (h : a.bits r = answer v) :
    (payload a).bits r = BitVec.ofInt 128 (v.1.getD 0) := by
  rw [payload, Word.bits_slice, h, answer, BitVec.extractLsb'_append_eq_right]

theorem yes_eq {a : Word C 130} {v : Option ℤ × Bool} (h : a.bits r = answer v) :
    (isSet a 128).test r = v.1.isSome := by
  rw [isSet_eq, h, answer, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool, lt_self_iff_false, Nat.sub_self,
    ↓reduceIte, decide_true, Bool.true_and]
  rfl

theorem tie_eq {a : Word C 130} {v : Option ℤ × Bool} (h : a.bits r = answer v) :
    (isSet a 129).test r = v.2 := by
  rw [isSet_eq, h, answer, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool, lt_self_iff_false, Nat.sub_self,
    ↓reduceIte, decide_true, Bool.true_and]
  rfl

abbrev Result (C : Context) (m : ℕ) := Word C (1+64*m)

def ok (a : Result C m) := isSet a (64*m)
def values (a : Result C m) := a.slice 0 (64*m)

theorem ok_cat (a : Flag C) (v : Word C (64*m)) (r : C.Input) :
    (ok ((flagWord a).cat v)).test r = a.test r := by
  rw [ok, isSet_eq, Word.bits_cat, flagWord_eq, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool, lt_self_iff_false, Nat.sub_self,
    ↓reduceIte, decide_true, Bool.true_and]

theorem values_cat (a : Word C 1) (v : Word C (64*m)) (r : C.Input) :
    (values (a.cat v)).bits r = v.bits r := by
  rw [values, Word.bits_slice, Word.bits_cat, BitVec.extractLsb'_append_eq_right]

def Stores (r : C.Input) (v : Result C m) (finish : ZV k → α) (out : Option α) :=
  (ok v).test r = out.isSome ∧
  ∀ z, out = some z → ∃ y, finish y = z ∧ ∀ i : Fin k,
    blockAt 64 ((values v).bits r) i.val = BitVec.ofInt 64 (y i)

theorem Stores.transport {v : Result C m} {D : Context} {s : D.Input} {u : Result D m}
    {f : ZV k → α} {out : Option α} (h : Stores r v f out) (hu : u.bits s = v.bits r) :
    Stores s u f out := by
  unfold Stores ok values at *
  simp only [isSet_eq, Word.bits_slice, hu] at *
  exact h

def halt (m : ℕ) (b : Bool) : Result C m := (flagWord (.lit b)).cat (.constant (64*m) 0)

theorem failed (m : ℕ) (r : C.Input) (f : ZV k → α) :
    Stores r (halt m false) f none :=
  ⟨by rw [halt, ok_cat]; rfl, by simp⟩

theorem complete_empty (m : ℕ) (r : C.Input) (f : ZV 0 → α) :
    Stores r (halt m true) f (some (f 0)) :=
  ⟨by rw [halt, ok_cat]; rfl, fun _ h ↦ ⟨0,Option.some.inj h,fun i ↦ Fin.elim0 i⟩⟩

def prepend (a : U64 C) (v : Result C m) : Result C m :=
  (flagWord (ok v)).cat (((values v).cat a).slice 0 (64*m))

theorem Stores.push {v : Result C m} {a : U64 C} {x : ℤ}
    {f : ZV (k+1) → α} {out : Option α} (hk : k+1 ≤ m)
    (h : Stores r v (fun y ↦ f (Fin.cons x y)) out) (ha : a.bits r = BitVec.ofInt 64 x) :
    Stores r (prepend a v) f out := by
  refine ⟨by rw [prepend, ok_cat, h.1], ?_⟩
  intro z hz
  obtain ⟨y,hy,he⟩ := h.2 z hz
  refine ⟨Fin.cons x y,hy,fun i ↦ ?_⟩
  rw [prepend, values_cat, Word.bits_slice, Word.bits_cat, ha, blockAt,
    BitVec.extractLsb'_extractLsb'_of_le (by omega)]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact BitVec.extractLsb'_append_eq_right
  | succ i =>
    rw [Fin.cons_succ]
    exact (append_next _ _ i.val).trans (he i)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
