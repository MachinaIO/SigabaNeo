import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSaveResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsStack

/-!
# The first eight local stores before the refinement test
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left words)
set_option exponentiation.threshold 512

/-- The 256-bit comparison operand omits two low words and the top one. -/
def operand (X : ℕ) := X / 2^64 % 2^256

theorem operand_lt (X : ℕ) : operand X < 2^256 := Nat.mod_lt _ (by decide)

theorem operand_word (X : ℕ) {i : ℕ} (hi : i < 8) :
    Fixed.word (operand X) i = Fixed.word X (i+2) := by
  rw [← Save.word_shift,Fixed.word,Fixed.word,operand,← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self (X / 2^64) (2^(32*i)) (2^32),← pow_add,Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by omega)

def firstWord (X : ℕ) := Fixed.word X 2

theorem clear_zero (X : ℕ) {i : ℕ} (hi : 0 < i) (hi' : i < 8) :
    0 % 2^32 = words (firstWord X) 0 i := by
  have lt : firstWord X < 2^32 := Nat.mod_lt _ (by decide)
  have h := lt.trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 32 ≤ 32*i by omega))
  rw [Bounds.Stack.words,ite_eq_left hi',Fixed.word,Nat.div_eq_of_lt h]

def other : List WriteSet := [field 1,field 2,field 3,field 4,field 5,field 6,field 7]
def initWrites : List WriteSet := other ++ [field 0]

theorem writes_other (l : Loc) : written other l ↔ ∃ i, 1 ≤ i ∧ i < 8 ∧ field i l := by
  constructor
  · rintro (a|a|a|a|a|a|a|a)
    · exact ⟨1,by decide,by decide,a⟩
    · exact ⟨2,by decide,by decide,a⟩
    · exact ⟨3,by decide,by decide,a⟩
    · exact ⟨4,by decide,by decide,a⟩
    · exact ⟨5,by decide,by decide,a⟩
    · exact ⟨6,by decide,by decide,a⟩
    · exact ⟨7,by decide,by decide,a⟩
    · exact a.elim
  · rintro ⟨i,lo,hi,e⟩
    interval_cases i <;> simp [other,written,e]

theorem writes_init : written initWrites = left := by
  funext l
  have aux : written initWrites l ↔ written other l ∨ field 0 l := by
    simp only [initWrites,other,List.cons_append,List.nil_append,written,blank,or_false,or_assoc]
  apply propext
  rw [aux,writes_other]
  constructor
  · rintro (⟨i,_,hi,e⟩|h)
    · exact ⟨i,hi,e⟩
    · exact ⟨0,by decide,h⟩
  · rintro ⟨i,hi,e⟩
    by_cases eq : i = 0
    · subst i;exact .inr e
    · exact .inl ⟨i,by omega,hi,e⟩

theorem left_free (l : Loc) (h : left l) : ¬ stable l := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact id

def waitingTail (work : Buffer) (X : ℕ) := (499,0)::arrived work X

theorem Input.initStack (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 531 (arrived work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M (image (firstWord X) 0 M) s z left ∧
      Abs z 543 (waitingTail work X) := by
  intro P
  have dev := layout key draw work k heap
  have hk := h.round
  have flag : (if (u k).toNat % 2^32 = 0 then (1:UInt64) else 0) = 0 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  have rd := (readRound key draw work heap headLane hk.2).transport args_stable hm.args
  have store (i : ℕ) (lo : 0 < i) (hi : i < 8) :=
    Bounds.Stack.store key draw work k heap (m := M) (i := i) (by omega) (clear_zero X lo hi)
  have first : (u (Fixed.word X 2)).toNat % 2^32 = words (firstWord X) 0 0 := by
    rw [word_small]
    change firstWord X = firstWord X / 2^0 % 2^32
    have lt : firstWord X < 2^32 := Nat.mod_lt _ (by decide)
    rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt lt]
  rw [← writes_init]
  exact block (R := stable) (M := M) (N := image (firstWord X) 0 M)
    hs (dev.code headLane) (dev.window headLane) 12 [u k] initWrites (waitingTail work X) rfl
    (by rw [writes_init];exact left_free)
    ⟨rd,store 1 (by decide) (by decide),
      store 2 (by decide) (by decide),
      store 3 (by decide) (by decide),
      store 4 (by decide) (by decide),
      store 5 (by decide) (by decide),
      store 6 (by decide) (by decide),
      store 7 (by decide) (by decide),
      Bounds.Stack.store key draw work k heap (m := M) (i := 0) (by decide) first,
      congrArg some flag,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
