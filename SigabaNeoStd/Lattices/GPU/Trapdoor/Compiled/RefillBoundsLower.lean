import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsUpper
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSub

/-!
# Instructions 947 to 998 of decision_refill_kernel

The leader writes the first seven words of the reduced lower endpoint into the first
array of its local frame. A value below 256 enters at 947, stores zeros and jumps to 999.
Any other value enters at 963 and stores the words of the value minus 256. Both paths
meet at 999 with word `i` of the result in the registers 801, 800, 799, 798, 797, 796,
802 and 795, in this order.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst (fill ext word_small)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

/-- Every register written by instructions 963 to 995, newest first. -/
def borrows (x : ℕ) (ρ : SymRegs) : SymRegs :=
  (802,low32 (lowAcc x 6))::(821,lowAcc x 6)::(820,ext (lowAcc x 5))::
  (796,low32 (lowAcc x 5))::(819,lowAcc x 5)::(818,ext (lowAcc x 4))::
  (797,low32 (lowAcc x 4))::(817,lowAcc x 4)::(816,ext (lowAcc x 3))::
  (798,low32 (lowAcc x 3))::(815,lowAcc x 3)::(814,ext (lowAcc x 2))::
  (799,low32 (lowAcc x 2))::(813,lowAcc x 2)::(812,ext (lowAcc x 1))::
  (800,low32 (lowAcc x 1))::(811,lowAcc x 1)::(810,ext (lowAcc x 0))::
  (801,low32 (lowAcc x 0))::(809,lowAcc x 0)::
  (808,low32 (u (Fixed.word x 1)))::(807,low32 (u (Fixed.word x 2)))::
  (806,low32 (u (Fixed.word x 3)))::(805,low32 (u (Fixed.word x 4)))::
  (804,low32 (u (Fixed.word x 5)))::(803,low32 (u (Fixed.word x 6)))::ρ

/-- Registers on arrival at instruction 999. -/
def bounded (x d : ℕ) (r : Rest) : SymRegs :=
  (795,u (Fixed.word (x-256) 7))::(802,u (Fixed.word (x-256) 6))::
    (796,u (Fixed.word (x-256) 5))::(797,u (Fixed.word (x-256) 4))::
    (798,u (Fixed.word (x-256) 3))::(799,u (Fixed.word (x-256) 2))::
    (800,u (Fixed.word (x-256) 1))::(801,u (Fixed.word (x-256) 0))::summed x d r

/-- The seven stores of either path. -/
def stores : List WriteSet :=
  [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,Stack.field 5,
    Stack.field 6]

theorem stores_eq : written stores = Stack.low := by
  funext a
  simp only [stores,written,blank,or_false,Stack.low]
  apply propext
  constructor
  · rintro (e|e|e|e|e|e|e)
    exacts [⟨0,by decide,e⟩,⟨1,by decide,e⟩,⟨2,by decide,e⟩,⟨3,by decide,e⟩,
      ⟨4,by decide,e⟩,⟨5,by decide,e⟩,⟨6,by decide,e⟩]
  · rintro ⟨i,hi,e⟩
    interval_cases i <;> simp only [e,true_or,or_true]

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

variable {x d : ℕ} {r : Rest} {s : Thread} {M m : Mem}

/-- A stored zero is the matching word of a difference that saturates at zero. -/
theorem zero_stored (hx : x < 256) (i : ℕ) (hi : i < 8) :
    0 % 2^32 = Stack.words (x-256) 256 i := by
  rw [Stack.words,ite_eq_left hi,Nat.sub_eq_zero_of_le hx.le]
  simp [Fixed.word]

/-- The low half of each accumulator is stored as the matching word of the difference. -/
theorem stored (hx : 256 ≤ x) (i : ℕ) (hi : i < 8) :
    (low32 (lowAcc x i)).toNat % 2^32 = Stack.words (x-256) 256 i := by
  rw [Stack.words,ite_eq_left hi,lowAcc_word hx,word_small]

/-- A value below 256 stores seven zero words and jumps to 999. -/
theorem lowerZero (hx : x < 256) (hs : Abs s 947 (summed x d r)) :
    ∃ z, Lane (machine key draw work k heap) headLane blank M (Stack.image (x-256) 256 m)
        s z Stack.low ∧ Abs z 999 (bounded x d r) := by
  let P := machine key draw work k heap
  have dev := layout key draw work k heap
  have hc := dev.code headLane
  have hw := dev.window headLane
  have put (i : ℕ) (hi : i < 8) :=
    Stack.store (m := m) (y := 256) key draw work k heap (show i < 16 by omega)
      (zero_stored hx i hi)
  obtain ⟨z,wr,hz⟩ := Block.block (P := P) (t := headLane) (R := blank) (M := M)
    (N := Stack.image (x-256) 256 m) hs hc hw 15 [] stores (bounded x d r) rfl
    (fun _ _ e => e.elim)
    ⟨put 0 (by decide),put 1 (by decide),put 2 (by decide),put 3 (by decide),
      put 4 (by decide),put 5 (by decide),put 6 (by decide),
      congrArg some (zero_word hx 7),congrArg some (zero_word hx 6),
      congrArg some (zero_word hx 5),congrArg some (zero_word hx 4),
      congrArg some (zero_word hx 3),congrArg some (zero_word hx 2),
      congrArg some (zero_word hx 1),congrArg some (zero_word hx 0),by live⟩
  obtain ⟨a,jump,ha⟩ := branch (P := P) (t := headLane) (R := blank) (M := M)
    (N := Stack.image (x-256) 256 m) hz hc (dest := 999) (g := none) rfl rfl
  rw [stores_eq] at wr
  exact ⟨a,wr.after jump (fun _ _ e => e.elim),ha⟩

/-- A value of at least 256 runs the borrow chain and falls through to 999. -/
theorem lowerChain (hx : 256 ≤ x) (hs : Abs s 963 (summed x d r)) :
    ∃ z, Lane (machine key draw work k heap) headLane blank M (Stack.image (x-256) 256 m)
        s z Stack.low ∧ Abs z 999 (bounded x d r) := by
  let P := machine key draw work k heap
  let N := Stack.image (x-256) 256 m
  let ρ := summed x d r
  have dev := layout key draw work k heap
  have hc := dev.code headLane
  have hw := dev.window headLane
  have none (l : Loc) (W : WriteSet) (_ : W l) : ¬blank l := fun e => e.elim
  have put (i : ℕ) (hi : i < 8) :=
    Stack.store (m := m) (y := 256) key draw work k heap (show i < 16 by omega)
      (stored hx i hi)
  obtain ⟨s₀,l₀,h₀⟩ := Block.block (P := P) (t := headLane) (R := blank) (M := M) (N := N)
    hs hc hw 9 [] [Stack.field 0] ((borrows x ρ).drop 18) rfl (fun _ _ e => e.elim)
    ⟨put 0 (by decide),by live⟩
  obtain ⟨t₁,k₁,g₁⟩ := fill (R := blank) (M := M) (N := N) (dst := 810) (src := 809)
    h₀ hc rfl rfl
  obtain ⟨s₁,l₁,h₁⟩ := Block.block (R := blank) (M := M) (N := N)
    g₁ hc hw 3 [] [Stack.field 1] ((borrows x ρ).drop 15) rfl (fun _ _ e => e.elim)
    ⟨put 1 (by decide),by live⟩
  obtain ⟨t₂,k₂,g₂⟩ := fill (R := blank) (M := M) (N := N) (dst := 812) (src := 811)
    h₁ hc rfl rfl
  obtain ⟨s₂,l₂,h₂⟩ := Block.block (R := blank) (M := M) (N := N)
    g₂ hc hw 3 [] [Stack.field 2] ((borrows x ρ).drop 12) rfl (fun _ _ e => e.elim)
    ⟨put 2 (by decide),by live⟩
  obtain ⟨t₃,k₃,g₃⟩ := fill (R := blank) (M := M) (N := N) (dst := 814) (src := 813)
    h₂ hc rfl rfl
  obtain ⟨s₃,l₃,h₃⟩ := Block.block (R := blank) (M := M) (N := N)
    g₃ hc hw 3 [] [Stack.field 3] ((borrows x ρ).drop 9) rfl (fun _ _ e => e.elim)
    ⟨put 3 (by decide),by live⟩
  obtain ⟨t₄,k₄,g₄⟩ := fill (R := blank) (M := M) (N := N) (dst := 816) (src := 815)
    h₃ hc rfl rfl
  obtain ⟨s₄,l₄,h₄⟩ := Block.block (R := blank) (M := M) (N := N)
    g₄ hc hw 3 [] [Stack.field 4] ((borrows x ρ).drop 6) rfl (fun _ _ e => e.elim)
    ⟨put 4 (by decide),by live⟩
  obtain ⟨t₅,k₅,g₅⟩ := fill (R := blank) (M := M) (N := N) (dst := 818) (src := 817)
    h₄ hc rfl rfl
  obtain ⟨s₅,l₅,h₅⟩ := Block.block (R := blank) (M := M) (N := N)
    g₅ hc hw 3 [] [Stack.field 5] ((borrows x ρ).drop 3) rfl (fun _ _ e => e.elim)
    ⟨put 5 (by decide),by live⟩
  obtain ⟨t₆,k₆,g₆⟩ := fill (R := blank) (M := M) (N := N) (dst := 820) (src := 819)
    h₅ hc rfl rfl
  obtain ⟨s₆,l₆,h₆⟩ := Block.block (R := blank) (M := M) (N := N)
    g₆ hc hw 3 [] [Stack.field 6] (borrows x ρ) rfl (fun _ _ e => e.elim)
    ⟨put 6 (by decide),by live⟩
  obtain ⟨z,e,hz⟩ := straight (R := blank) (M := M) (N := N) h₆ hc hw 3 []
    (bounded x d r) rfl
    ⟨congrArg some (lowTop_eq hx),congrArg some (lowAcc_word hx 6),
      congrArg some (lowAcc_word hx 5),congrArg some (lowAcc_word hx 4),
      congrArg some (lowAcc_word hx 3),congrArg some (lowAcc_word hx 2),
      congrArg some (lowAcc_word hx 1),congrArg some (lowAcc_word hx 0),by live⟩
  have a₆ := l₆.after e (none · _)
  have a₅ := l₅.append (k₆.before a₆) (none · _)
  have a₄ := l₄.append (k₅.before a₅) (none · _)
  have a₃ := l₃.append (k₄.before a₄) (none · _)
  have a₂ := l₂.append (k₃.before a₃) (none · _)
  have a₁ := l₁.append (k₂.before a₂) (none · _)
  have all := l₀.append (k₁.before a₁) (none · _)
  refine ⟨z,?_,hz⟩
  rw [← stores_eq]
  convert all using 1
  funext l
  simp only [stores,written,blank,or_false]

/-- Instructions 947 to 998, entered at 947 or 963, store words 0 to 6 of the lower
endpoint reduced by 256 and saturated at zero, and reach 999 with all eight words. -/
theorem lowerRun (hs : Abs s (if x < 256 then 947 else 963) (summed x d r)) :
    ∃ z, Lane (machine key draw work k heap) headLane blank M (Stack.image (x-256) 256 m)
        s z Stack.low ∧ Abs z 999 (bounded x d r) := by
  by_cases h : x < 256
  · rw [ite_eq_left h] at hs
    exact lowerZero h hs
  · rw [ite_eq_right h] at hs
    exact lowerChain (by omega) hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
