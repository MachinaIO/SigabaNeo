import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSaveResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsStack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillShift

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
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left words)
set_option exponentiation.threshold 512

/-- The 256-bit comparison operand omits two low words, the bits below the
scale of the base and the bits above. -/
def operand (base X : ℕ) := X / 2^(64+Decision.shift base) % 2^256

theorem operand_lt (base X : ℕ) : operand base X < 2^256 := Nat.mod_lt _ (by decide)

theorem operand_word (base X : ℕ) {i : ℕ} (hi : i < 8) :
    Fixed.word (operand base X) i = Fixed.word (X / 2^Decision.shift base) (i+2) := by
  have split : (2:ℕ)^256 = 2^(32*i)*2^(256-32*i) := by rw [← pow_add];congr 1;omega
  rw [Fixed.word,Fixed.word,operand,split,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)),Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,← pow_add,← pow_add,
    show 64+Decision.shift base+32*i = Decision.shift base+32*(i+2) by ring]

/-- In base two the operand consists of accumulator words. -/
theorem operand_binary {base : ℕ} (hb : Decision.shift base = 0) (X : ℕ) {i : ℕ} (hi : i < 8) :
    Fixed.word (operand base X) i = Fixed.word X (i+2) := by
  rw [operand_word base X hi,hb,pow_zero,Nat.div_one]

def firstWord (base X : ℕ) := Fixed.word (operand base X) 0

theorem clear_zero (base X : ℕ) {i : ℕ} (hi : 0 < i) (hi' : i < 8) :
    0 % 2^32 = words (firstWord base X) 0 i := by
  have lt : firstWord base X < 2^32 := Nat.mod_lt _ (by decide)
  have h := lt.trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 32 ≤ 32*i by omega))
  rw [Bounds.Stack.words,ite_eq_left hi',Fixed.word,Nat.div_eq_of_lt h]

theorem first_word (base X : ℕ) : words (firstWord base X) 0 0 = Fixed.word (operand base X) 0 := by
  have lt : firstWord base X < 2^32 := Nat.mod_lt _ (by decide)
  change firstWord base X / 2^0 % 2^32 = _
  rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt lt]
  rfl

/-- A shifted pair stores the matching operand word. -/
theorem pair_word (base X : ℕ) {i : ℕ} (hi : i < 8) :
    (Pair.cut (Pair.pair X (i+2)) (Decision.shift base)).toNat % 2^32 =
      Fixed.word (operand base X) i := by
  rw [operand_word base X hi]
  exact Pair.cut_word ((Decision.shift_le base).trans (by decide)) X (i+2)

theorem shift_fits (base : ℕ) : Decision.shift base < 2^64 :=
  lt_of_le_of_lt (Decision.shift_le base) (by decide)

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

/-- Registers before the saved bound is loaded. The split shape keeps the
zero-extended words two and three, their pair and its shifted value. -/
def waitingTail (σ : Shape) (base : ℕ) (work : Buffer) (X : ℕ) : SymRegs :=
  match σ with
  | .binary => (499,0)::arrived work X
  | .split => (504,0)::(503,Pair.cut (Pair.pair X 2) (Decision.shift base))::
      (502,Pair.pair X 2)::(501,Pair.half X 2)::(500,Pair.half X 3)::arrived work X

theorem Shape.Input.initStack (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hs : Abs s (σ.pc 531) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M (image (firstWord base X) 0 M) s z left ∧
      Abs z (σ.pc 543) (waitingTail σ base work X) := by
  intro P
  have hk := h.round
  have flag : (if (u k).toNat % 2^32 = 0 then (1:UInt64) else 0) = 0 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  have rd := (σ.readRound base w key draw work heap headLane hk.2).transport args_stable hm.args
  have store (i : ℕ) (lo : 0 < i) (hi : i < 8) :=
    Bounds.Stack.store σ base w key draw work k heap (m := M) (i := i) (by omega)
      (clear_zero base X lo hi)
  rw [← writes_init]
  cases σ
  · have dev := Shape.binary.layout base w key draw work k heap
    have first : (u (Fixed.word X 2)).toNat % 2^32 = words (firstWord base X) 0 0 := by
      rw [word_small,first_word,operand_binary (h.binary rfl) X (by decide)]
    exact block (R := stable) (M := M) (N := image (firstWord base X) 0 M)
      hs (dev.code headLane) (dev.window headLane) 12 [u k] initWrites
      (waitingTail .binary base work X) rfl
      (by rw [writes_init];exact left_free)
      ⟨rd,store 1 (by decide) (by decide),
        store 2 (by decide) (by decide),
        store 3 (by decide) (by decide),
        store 4 (by decide) (by decide),
        store 5 (by decide) (by decide),
        store 6 (by decide) (by decide),
        store 7 (by decide) (by decide),
        Bounds.Stack.store Shape.binary base w key draw work k heap (m := M) (i := 0)
          (by decide) first,
        congrArg some flag,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have dev := Shape.split.layout base w key draw work k heap
    have first : (Pair.cut (Pair.pair X 2) (Decision.shift base)).toNat % 2^32 =
        words (firstWord base X) 0 0 := by
      rw [first_word]
      exact pair_word base X (i := 0) (by decide)
    exact block (R := stable) (M := M) (N := image (firstWord base X) 0 M)
      hs (dev.code headLane) (dev.window headLane) 16 [u k] initWrites
      (waitingTail .split base work X) rfl
      (by rw [writes_init];exact left_free)
      ⟨rd,store 1 (by decide) (by decide),
        store 2 (by decide) (by decide),
        store 3 (by decide) (by decide),
        store 4 (by decide) (by decide),
        store 5 (by decide) (by decide),
        store 6 (by decide) (by decide),
        store 7 (by decide) (by decide),
        Immediate.step (k := Decision.shift base) (shift_fits base) rfl rfl
          ⟨Bounds.Stack.store Shape.split base w key draw work k heap (m := M) (i := 0)
            (by decide) first,
          congrArg some flag,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
