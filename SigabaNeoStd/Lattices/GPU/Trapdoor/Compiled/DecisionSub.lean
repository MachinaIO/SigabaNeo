import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSubWords

/-!
# Instructions 824 to 860 of decision_first_kernel

Thread zero writes the first seven words of the lower interval endpoint into its local
array. A value below 256 enters at 824 and stores zeros. Any other value enters at 835 and
stores the words of the value minus 256. Both paths meet at 861 with word 6 in register
735, word 7 in register 736 and word 7 shifted to the high half in register 737.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 512

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc}

section
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ : SymRegs}

/-- One arithmetic shift of a 64-bit register by 63. -/
theorem fill {v : UInt64} {src dst : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.shr 64 true) dst [.reg src,.imm 63]))
    (hr : look ρ src = some v) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,ext v)::ρ) := by
  apply aluStep h hc hi rfl [v.toNat,63] _ rfl
  · exact ext_apply v
  · simp [TState.val,h.2.2 _ _ hr]

end

/-- Every register written by instructions 835 to 854, newest first. -/
def borrows (x : ℕ) (ρ : SymRegs) : SymRegs :=
  (750,subAcc x 6)::(749,ext (subAcc x 5))::(748,subAcc x 5)::(747,ext (subAcc x 4))::
  (746,subAcc x 4)::(745,ext (subAcc x 3))::(744,subAcc x 3)::(743,ext (subAcc x 2))::
  (742,subAcc x 2)::(741,ext (subAcc x 1))::(740,subAcc x 1)::(739,ext (subAcc x 0))::
  (738,subAcc x 0)::ρ

/-- Registers on arrival at instruction 861. -/
def subtracted (x y : ℕ) (acc : ℕ) : SymRegs :=
  (735,u (Fixed.word (x-256) 6))::(736,u (Fixed.word (x-256) 7))::
    (737,u (Fixed.word (x-256) 7 * 2^32))::added x y acc 1572864 1572896

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

variable {x y : ℕ} {acc : ℕ} {s : Thread} {M m : Mem}

/-- A zero value stores seven zero words and jumps to 861. -/
theorem subZero
    (hs : Abs s 824 (added 0 y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero blank M (Stack.image (0-256) 256 m)
        s z (written [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
          Stack.field 5,Stack.field 6]) ∧
      Abs z 861 (subtracted 0 y acc) := by
  let P := machine base w key draw work coins heap
  have dev := layout base w key draw work coins heap
  have hc := dev.code threadZero
  have hw := dev.window threadZero
  have put (i : ℕ) (hi : i < 16) (e : 0 % 2^32 = Stack.words (0-256) 256 i) :=
    Stack.store (m := m) (x := 0-256) (y := 256) base w key draw work coins heap hi (v := 0) e
  obtain ⟨z,wr,hz⟩ := Block.block (P := P) (t := threadZero) (R := blank) (M := M)
    (N := Stack.image (0-256) 256 m) hs hc hw 10 []
    [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,Stack.field 5,
      Stack.field 6] (subtracted 0 y acc) rfl (fun _ _ k => k.elim)
    ⟨put 0 (by decide) rfl,put 1 (by decide) rfl,put 2 (by decide) rfl,put 3 (by decide) rfl,
      put 4 (by decide) rfl,put 5 (by decide) rfl,put 6 (by decide) rfl,by live⟩
  obtain ⟨d,jump,hd⟩ := branch (P := P) (t := threadZero) (R := blank) (M := M)
    (N := Stack.image (0-256) 256 m) hz hc (dest := 861) (g := none) rfl rfl
  exact ⟨d,wr.after jump (fun _ _ k => k.elim),hd⟩

/-- A value of at least 256 runs the borrow chain and falls through to 861. -/
theorem subChain (hx : 256 ≤ x)
    (hs : Abs s 835 (added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero blank M (Stack.image (x-256) 256 m)
        s z (written [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
          Stack.field 5,Stack.field 6]) ∧
      Abs z 861 (subtracted x y acc) := by
  let P := machine base w key draw work coins heap
  let N := Stack.image (x-256) 256 m
  let ρ := added x y acc 1572864 1572896
  have dev := layout base w key draw work coins heap
  have hc := dev.code threadZero
  have hw := dev.window threadZero
  have none (l : Loc) (W : WriteSet) (_ : W l) : ¬blank l := fun k => k.elim
  have put (i : ℕ) (hi : i < 16) {v : ℕ} (e : v % 2^32 = Stack.words (x-256) 256 i) :=
    Stack.store (m := m) base w key draw work coins heap hi e
  obtain ⟨s₀,l₀,h₀⟩ := Block.block (P := P) (t := threadZero) (R := blank) (M := M) (N := N)
    hs hc hw 2 [] [Stack.field 0] ((borrows x ρ).drop 12) rfl (fun _ _ k => k.elim)
    ⟨put 0 (by decide) (sub_word_zero hx),by live⟩
  obtain ⟨t₁,k₁,g₁⟩ := fill (R := blank) (M := M) (N := N) (dst := 739) (src := 738) h₀ hc rfl rfl
  obtain ⟨s₁,l₁,h₁⟩ := Block.block (R := blank) (M := M) (N := N)
    g₁ hc hw 2 [] [Stack.field 1] ((borrows x ρ).drop 10) rfl (fun _ _ k => k.elim)
    ⟨put 1 (by decide) (sub_word hx 0),by live⟩
  obtain ⟨t₂,k₂,g₂⟩ := fill (R := blank) (M := M) (N := N) (dst := 741) (src := 740) h₁ hc rfl rfl
  obtain ⟨s₂,l₂,h₂⟩ := Block.block (R := blank) (M := M) (N := N)
    g₂ hc hw 2 [] [Stack.field 2] ((borrows x ρ).drop 8) rfl (fun _ _ k => k.elim)
    ⟨put 2 (by decide) (sub_word hx 1),by live⟩
  obtain ⟨t₃,k₃,g₃⟩ := fill (R := blank) (M := M) (N := N) (dst := 743) (src := 742) h₂ hc rfl rfl
  obtain ⟨s₃,l₃,h₃⟩ := Block.block (R := blank) (M := M) (N := N)
    g₃ hc hw 2 [] [Stack.field 3] ((borrows x ρ).drop 6) rfl (fun _ _ k => k.elim)
    ⟨put 3 (by decide) (sub_word hx 2),by live⟩
  obtain ⟨t₄,k₄,g₄⟩ := fill (R := blank) (M := M) (N := N) (dst := 745) (src := 744) h₃ hc rfl rfl
  obtain ⟨s₄,l₄,h₄⟩ := Block.block (R := blank) (M := M) (N := N)
    g₄ hc hw 2 [] [Stack.field 4] ((borrows x ρ).drop 4) rfl (fun _ _ k => k.elim)
    ⟨put 4 (by decide) (sub_word hx 3),by live⟩
  obtain ⟨t₅,k₅,g₅⟩ := fill (R := blank) (M := M) (N := N) (dst := 747) (src := 746) h₄ hc rfl rfl
  obtain ⟨s₅,l₅,h₅⟩ := Block.block (R := blank) (M := M) (N := N)
    g₅ hc hw 2 [] [Stack.field 5] ((borrows x ρ).drop 2) rfl (fun _ _ k => k.elim)
    ⟨put 5 (by decide) (sub_word hx 4),by live⟩
  obtain ⟨t₆,k₆,g₆⟩ := fill (R := blank) (M := M) (N := N) (dst := 749) (src := 748) h₅ hc rfl rfl
  obtain ⟨s₆,l₆,h₆⟩ := Block.block (R := blank) (M := M) (N := N)
    g₆ hc hw 2 [] [Stack.field 6] (borrows x ρ) rfl (fun _ _ k => k.elim)
    ⟨put 6 (by decide) (sub_word hx 5),by live⟩
  obtain ⟨z,k,hz⟩ := straight (R := blank) (M := M) (N := N) h₆ hc hw 6 []
    (subtracted x y acc) rfl
    ⟨congrArg some (subAcc_low hx),congrArg some (subTop_eq hx),
      congrArg some (subTop_high hx),by live⟩
  have a₆ := l₆.after k (none · _)
  have a₅ := l₅.append (k₆.before a₆) (none · _)
  have a₄ := l₄.append (k₅.before a₅) (none · _)
  have a₃ := l₃.append (k₄.before a₄) (none · _)
  have a₂ := l₂.append (k₃.before a₃) (none · _)
  have a₁ := l₁.append (k₂.before a₂) (none · _)
  have all := l₀.append (k₁.before a₁) (none · _)
  refine ⟨z,?_,hz⟩
  convert all using 1
  funext l
  simp only [written,blank,or_false]

/-- Thread zero runs the subtraction entered at 824 or 835, stores words 0 to 6 of
`x - 256` and reaches 861 with words 6 and 7 in registers 735, 736 and 737. -/
theorem subRun (_ : x < 2^230) (h₂ : x % 2^64 = 0)
    (hs : Abs s (if x < 256 then 824 else 835) (added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero blank M (Stack.image (x-256) 256 m)
        s z (written [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
          Stack.field 5,Stack.field 6]) ∧
      Abs z 861 ((735,u (Fixed.word (x-256) 6))::(736,u (Fixed.word (x-256) 7))::
        (737,u (Fixed.word (x-256) 7 * 2^32))::added x y acc 1572864 1572896) := by
  by_cases h : x < 256
  · obtain rfl : x = 0 := by omega
    exact subZero hs
  · rw [ite_eq_right h] at hs
    exact subChain (by omega) hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
