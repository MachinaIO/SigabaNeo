import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRoundWords

/-!
# Instructions 702 to 768 of decision_first_kernel

The nine words of a product enter in registers 579, 589, 599, 609, 619, 629, 639,
649 and 654. Instructions 702 to 730 form the eight words of the product shifted
right by 36 bits and test the discarded bits. A product divisible by `2^64` has
none, so the branch at 731 skips the increment chain 732 to 768 and lands on 769.
The register list below the entry words is arbitrary and is carried along.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 512

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ : SymRegs} {p : ℕ}

/-- One ALU instruction evaluated by `symOp`, over any register list. -/
theorem step {o : AluOp} {dst : Reg} {args : List (Src Reg)} {xs : List UInt64} {v : UInt64}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o dst args))
    (hs : sources ρ args = some xs) (hv : symOp o xs = some v) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,v)::ρ) :=
  op h hc hw hi hs (symOp_sound hv).2.2 (symOp_sound hv).2.1 v (symOp_sound hv).1

/-- A value already held may be listed again at the front. -/
theorem push {a : ℕ} {x : UInt64} (h : Abs s pc ρ) (hr : look ρ a = some x) :
    Abs s pc ((a,x)::ρ) :=
  ⟨h.1,h.2.1,fun r v hv => by
    unfold look at hv
    cases hb : Nat.beq a r <;> rw [hb] at hv
    · exact h.2.2 r v hv
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases hv
      exact h.2.2 _ _ hr⟩

/-- The nine product words and the 64-bit carry above word seven on arrival at 702. -/
def product (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (654,u (Fixed.word p 8))::(653,u (p / 2^256))::(649,u (Fixed.word p 7))::
    (639,u (Fixed.word p 6))::(629,u (Fixed.word p 5))::(619,u (Fixed.word p 4))::
    (609,u (Fixed.word p 3))::(599,u (Fixed.word p 2))::(589,u (Fixed.word p 1))::
    (579,u (Fixed.word p 0))::ρ

/-- Every register written by instructions 702 to 730, newest first. -/
def scratch (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (683,exact (u (Fixed.word p 0)) (u (Fixed.word p 1)))::
  (682,low32 (low32 (u (Fixed.word p 1) &&& 15) ||| u (Fixed.word p 0)))::
  (681,low32 (u (Fixed.word p 1) &&& 15))::
  (680,crown (u (p / 2^256)) (u (Fixed.word p 8)))::
  (679,low32 (low32 (shrw 64 (u (p / 2^256)) 4) &&& 4026531840))::
  (678,low32 (shrw 64 (u (p / 2^256)) 4))::(677,shrw 64 (u (p / 2^256)) 4)::
  (676,shrw 32 (u (Fixed.word p 8)) 4)::
  (675,join (u (Fixed.word p 8)) (u (Fixed.word p 7)))::
  (674,shl32 (u (Fixed.word p 8)) 28)::(673,shrw 32 (u (Fixed.word p 7)) 4)::
  (672,join (u (Fixed.word p 7)) (u (Fixed.word p 6)))::
  (671,shl32 (u (Fixed.word p 7)) 28)::(670,shrw 32 (u (Fixed.word p 6)) 4)::
  (669,join (u (Fixed.word p 6)) (u (Fixed.word p 5)))::
  (668,shl32 (u (Fixed.word p 6)) 28)::(667,shrw 32 (u (Fixed.word p 5)) 4)::
  (666,join (u (Fixed.word p 5)) (u (Fixed.word p 4)))::
  (665,shl32 (u (Fixed.word p 5)) 28)::(664,shrw 32 (u (Fixed.word p 4)) 4)::
  (663,join (u (Fixed.word p 4)) (u (Fixed.word p 3)))::
  (662,shl32 (u (Fixed.word p 4)) 28)::(661,shrw 32 (u (Fixed.word p 3)) 4)::
  (660,join (u (Fixed.word p 3)) (u (Fixed.word p 2)))::
  (659,shl32 (u (Fixed.word p 3)) 28)::(658,shrw 32 (u (Fixed.word p 2)) 4)::
  (657,join (u (Fixed.word p 2)) (u (Fixed.word p 1)))::
  (656,shl32 (u (Fixed.word p 2)) 28)::(655,shrw 32 (u (Fixed.word p 1)) 4)::
  product p ρ

/-- Instructions 702 to 730 run straight, for any product and any older registers. -/
theorem shift (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hs : Abs s 702 (product p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 731 (scratch p ρ) := by
  have r : Reach P t R M N s 702 _ := ⟨s,Lane.nil s,hs⟩
  iterate 29 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
  exact r

/-- The registers on arrival at 769. Registers 657, 660, 663, 666, 669, 672, 675 and
680 hold words zero to seven of `p / 2^36`, above the scratch and entry registers. -/
def rounded (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (680,u (Fixed.word (p / 2^36) 7))::(675,u (Fixed.word (p / 2^36) 6))::
    (672,u (Fixed.word (p / 2^36) 5))::(669,u (Fixed.word (p / 2^36) 4))::
    (666,u (Fixed.word (p / 2^36) 3))::(663,u (Fixed.word (p / 2^36) 2))::
    (660,u (Fixed.word (p / 2^36) 1))::(657,u (Fixed.word (p / 2^36) 0))::scratch p ρ

/-- A product below `2^266` that is divisible by `2^64` takes the branch at 731, the
only exit of instructions 702 to 768 it can reach, and arrives at 769 with its
quotient by `2^36`. -/
theorem round (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (h₁ : p < 2^266) (h₂ : p % 2^64 = 0)
    (hs : Abs s 702 (product p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 769 (rounded p ρ) := by
  obtain ⟨y,l,hy⟩ := shift (R := R) (M := M) (N := N) hc hw hs
  obtain ⟨z,k,hz⟩ := Block.taken (R := R) (M := M) (N := N) hy hc (dest := 769) rfl rfl
    (exact_word h₂)
  have hz := push hz (a := 657) (congrArg some (join_word p 0))
  have hz := push hz (a := 660) (congrArg some (join_word p 1))
  have hz := push hz (a := 663) (congrArg some (join_word p 2))
  have hz := push hz (a := 666) (congrArg some (join_word p 3))
  have hz := push hz (a := 669) (congrArg some (join_word p 4))
  have hz := push hz (a := 672) (congrArg some (join_word p 5))
  have hz := push hz (a := 675) (congrArg some (join_word p 6))
  have hz := push hz (a := 680) (congrArg some (crown_word h₁))
  exact ⟨z,l.before k,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
