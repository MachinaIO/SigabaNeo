import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPackRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRoundWords

/-!
# Instructions 391 to 457 of decision_first_kernel

The nine words of a product enter in registers 297, 307, 317, 327, 337, 347, 357,
367 and 372. Instructions 391 to 419 form the eight words of the product shifted
right by 36 bits and test the discarded bits. A product divisible by `2^144` has
none, so the branch at 420 skips the increment chain 421 to 457 and lands on 458.
The register list below the entry words is arbitrary and is carried along.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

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

/-- The nine product words and the 64-bit carry above word seven on arrival at 391. -/
def product (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (372,u (Fixed.word p 8))::(371,u (p / 2^256))::(367,u (Fixed.word p 7))::
    (357,u (Fixed.word p 6))::(347,u (Fixed.word p 5))::(337,u (Fixed.word p 4))::
    (327,u (Fixed.word p 3))::(317,u (Fixed.word p 2))::(307,u (Fixed.word p 1))::
    (297,u (Fixed.word p 0))::ρ

/-- Every register written by instructions 391 to 419, newest first. -/
def scratch (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (401,exact (u (Fixed.word p 0)) (u (Fixed.word p 1)))::
  (400,low32 (low32 (u (Fixed.word p 1) &&& 15) ||| u (Fixed.word p 0)))::
  (399,low32 (u (Fixed.word p 1) &&& 15))::
  (398,crown (u (p / 2^256)) (u (Fixed.word p 8)))::
  (397,low32 (low32 (shrw 64 (u (p / 2^256)) 4) &&& 4026531840))::
  (396,low32 (shrw 64 (u (p / 2^256)) 4))::(395,shrw 64 (u (p / 2^256)) 4)::
  (394,shrw 32 (u (Fixed.word p 8)) 4)::
  (393,join (u (Fixed.word p 8)) (u (Fixed.word p 7)))::
  (392,shl32 (u (Fixed.word p 8)) 28)::(391,shrw 32 (u (Fixed.word p 7)) 4)::
  (390,join (u (Fixed.word p 7)) (u (Fixed.word p 6)))::
  (389,shl32 (u (Fixed.word p 7)) 28)::(388,shrw 32 (u (Fixed.word p 6)) 4)::
  (387,join (u (Fixed.word p 6)) (u (Fixed.word p 5)))::
  (386,shl32 (u (Fixed.word p 6)) 28)::(385,shrw 32 (u (Fixed.word p 5)) 4)::
  (384,join (u (Fixed.word p 5)) (u (Fixed.word p 4)))::
  (383,shl32 (u (Fixed.word p 5)) 28)::(382,shrw 32 (u (Fixed.word p 4)) 4)::
  (381,join (u (Fixed.word p 4)) (u (Fixed.word p 3)))::
  (380,shl32 (u (Fixed.word p 4)) 28)::(379,shrw 32 (u (Fixed.word p 3)) 4)::
  (378,join (u (Fixed.word p 3)) (u (Fixed.word p 2)))::
  (377,shl32 (u (Fixed.word p 3)) 28)::(376,shrw 32 (u (Fixed.word p 2)) 4)::
  (375,join (u (Fixed.word p 2)) (u (Fixed.word p 1)))::
  (374,shl32 (u (Fixed.word p 2)) 28)::(373,shrw 32 (u (Fixed.word p 1)) 4)::
  product p ρ

/-- Instructions 391 to 419 run straight, for any product and any older registers. -/
theorem shift (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hs : Abs s 391 (product p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 420 (scratch p ρ) := by
  have r : Reach P t R M N s 391 _ := ⟨s,Lane.nil s,hs⟩
  iterate 29 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
  exact r

/-- The registers on arrival at 458. Registers 375, 378, 381, 384, 387, 390, 393 and
398 hold words zero to seven of `p / 2^36`, above the scratch and entry registers. -/
def rounded (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (398,u (Fixed.word (p / 2^36) 7))::(393,u (Fixed.word (p / 2^36) 6))::
    (390,u (Fixed.word (p / 2^36) 5))::(387,u (Fixed.word (p / 2^36) 4))::
    (384,u (Fixed.word (p / 2^36) 3))::(381,u (Fixed.word (p / 2^36) 2))::
    (378,u (Fixed.word (p / 2^36) 1))::(375,u (Fixed.word (p / 2^36) 0))::scratch p ρ

/-- A product below `2^266` that is divisible by `2^144` takes the branch at 420, the
only exit of instructions 391 to 457 it can reach, and arrives at 458 with its
quotient by `2^36`. -/
theorem round (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (h₁ : p < 2^266) (h₂ : p % 2^144 = 0)
    (hs : Abs s 391 (product p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 458 (rounded p ρ) := by
  obtain ⟨y,l,hy⟩ := shift (R := R) (M := M) (N := N) hc hw hs
  obtain ⟨z,k,hz⟩ := Block.taken (R := R) (M := M) (N := N) hy hc (dest := 458) rfl rfl
    (exact_word h₂)
  have hz := push hz (a := 375) (congrArg some (join_word p 0))
  have hz := push hz (a := 378) (congrArg some (join_word p 1))
  have hz := push hz (a := 381) (congrArg some (join_word p 2))
  have hz := push hz (a := 384) (congrArg some (join_word p 3))
  have hz := push hz (a := 387) (congrArg some (join_word p 4))
  have hz := push hz (a := 390) (congrArg some (join_word p 5))
  have hz := push hz (a := 393) (congrArg some (join_word p 6))
  have hz := push hz (a := 398) (congrArg some (crown_word h₁))
  exact ⟨z,l.before k,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
