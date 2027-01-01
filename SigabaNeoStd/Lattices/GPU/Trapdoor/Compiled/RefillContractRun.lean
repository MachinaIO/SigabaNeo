import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillContractWords

/-!
# Instructions 584 to 691 of decision_refill_kernel

Register 512 holds the row bound `R` and registers 500 to 506 and 498 hold the eight saved
tail words of `x`. Instructions 584 to 662 form the nine words of `x * R` and the carry above
the eighth word. Instructions 663 to 691 shift the product right by 36 bits and test the
discarded bits. The registers below the entry words are arbitrary and are carried along,
provided that none of them lies in the window 513 to 628 that these instructions write.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 512

/-! ## Discarding scratch registers -/

/-- The register of an entry lies in the window from `lo` to `hi`. -/
def inside (lo hi : ℕ) (p : ℕ × UInt64) : Bool := decide (lo ≤ p.1) && decide (p.1 ≤ hi)

/-- The register of an entry lies outside the window from `lo` to `hi`. -/
def outside (lo hi : ℕ) (p : ℕ × UInt64) : Bool := decide (p.1 < lo) || decide (hi < p.1)

theorem look_append {A ρ : SymRegs} {r : ℕ} {v : UInt64} (h : look (A ++ ρ) r = some v) :
    look A r = some v ∨ look ρ r = some v := by
  induction A with
  | nil => exact Or.inr h
  | cons p A ih =>
    obtain ⟨a,x⟩ := p
    change cond (Nat.beq a r) (some x) (look (A ++ ρ) r) = some v at h
    change cond (Nat.beq a r) (some x) (look A r) = some v ∨ _
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact ih h
    · exact Or.inl h

theorem look_skip {S ρ : SymRegs} {r : ℕ} (h : ∀ p ∈ S, p.1 ≠ r) :
    look (S ++ ρ) r = look ρ r := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    obtain ⟨a,x⟩ := p
    have ne : Nat.beq a r = false := by
      cases hb : Nat.beq a r
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) (h (a,x) List.mem_cons_self)
    change cond (Nat.beq a r) (some x) (look (S ++ ρ) r) = _
    rw [ne]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem look_mem {ρ : SymRegs} {r : ℕ} {v : UInt64} (h : look ρ r = some v) :
    ∃ p ∈ ρ, p.1 = r := by
  induction ρ with
  | nil => cases h
  | cons p ρ ih =>
    obtain ⟨a,x⟩ := p
    change cond (Nat.beq a r) (some x) (look ρ r) = some v at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · obtain ⟨p,hp,e⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp,e⟩
    · exact ⟨(a,x),List.mem_cons_self,Nat.eq_of_beq_eq_true hb⟩

/-- The newest `n` entries all lie in a window that the older entries avoid. They may be
replaced by any entries that the full list holds. -/
theorem keep {s : Thread} {pc lo hi : ℕ} {τ A ρ : SymRegs} (h : Abs s pc τ) (live : Live τ A)
    (n : ℕ) (hd : τ.drop n = ρ) (ht : (τ.take n).all (inside lo hi) = true)
    (hf : ρ.all (outside lo hi) = true) : Abs s pc (A ++ ρ) :=
  h.sub fun r v hv => by
    rcases look_append hv with k | k
    · exact live.sub r v k
    · obtain ⟨p,hp,rfl⟩ := look_mem k
      have out := List.all_eq_true.mp hf p hp
      rw [← List.take_append_drop n τ,hd,look_skip]
      · exact k
      · intro b hb e
        have ins := List.all_eq_true.mp ht b hb
        simp only [inside,outside,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ins out
        omega

/-! ## The multiplication rows -/

variable {σ : Shape} {base width : ℕ} {T : Type} {P : Machine T} {t : T} {W : WriteSet}
    {M N : Mem} {s : Thread} {ρ : SymRegs} {R x p : ℕ}

/-- Registers on arrival at instruction 584. Register 512 holds the factor, registers 500 to
506 hold words zero to six of `x` and register 498 holds word seven. -/
def tailStart (σ : Shape) (R x : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 512,u R)::(σ.reg 500,u (Fixed.word x 0))::(σ.reg 501,u (Fixed.word x 1))::(σ.reg 502,u
      (Fixed.word x 2))::
    (σ.reg 503,u (Fixed.word x 3))::(σ.reg 504,u (Fixed.word x 4))::(σ.reg 505,u (Fixed.word x 5))::
    (σ.reg 506,u (Fixed.word x 6))::(σ.reg 498,u (Fixed.word x 7))::ρ

/-- The nine product words and the 64-bit carry above word seven on arrival at 663. -/
def tailProduct (σ : Shape) (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 591,u (Fixed.word p 8))::(σ.reg 590,u (p / 2^256))::(σ.reg 586,u (Fixed.word p 7))::
    (σ.reg 576,u (Fixed.word p 6))::(σ.reg 566,u (Fixed.word p 5))::(σ.reg 556,u (Fixed.word p 4))::
    (σ.reg 546,u (Fixed.word p 3))::(σ.reg 536,u (Fixed.word p 2))::(σ.reg 526,u (Fixed.word p 1))::
    (σ.reg 517,u (Fixed.word p 0))::ρ

/-- The entries of `tailProduct` above the older registers. -/
def productWords (σ : Shape) (p : ℕ) : SymRegs := tailProduct σ p []

theorem start_outside (h : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true) :
    (tailStart σ R x ρ).all (outside (σ.reg 513) (σ.reg 628)) = true := by
  cases σ <;> exact h

/-- Instructions 584 to 662 leave the nine words of `x * R` and the carry above the eighth
word, and keep the entry registers. -/
theorem tailMul (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : x < 2^256)
    (hρ : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true)
        (hs : Abs s (σ.pc 584) (tailStart σ R x ρ)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z (σ.pc 663) (tailProduct σ (x * R) (tailStart σ R x ρ)) :=
        by
  shapes σ <;>
  · have r : Reach P t W M N s (σ.pc 584) _ := ⟨s,Lane.nil s,hs⟩
    iterate 79 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    obtain ⟨z,l,hz⟩ := r
    exact ⟨z,l,keep (A := productWords σ (x * R)) hz ⟨congrArg some (rowTop_eq hR hx),
      congrArg some (rowCarry_last hR hx),
      congrArg some (rowOut_eq hR 7),congrArg some (rowOut_eq hR 6),
      congrArg some (rowOut_eq hR 5),congrArg some (rowOut_eq hR 4),
      congrArg some (rowOut_eq hR 3),congrArg some (rowOut_eq hR 2),
      congrArg some (rowOut_eq hR 1),congrArg some (rowOut_eq hR 0),trivial⟩ 79 rfl rfl
      (start_outside hρ)⟩

/-! ## The 36-bit shift -/

/-- Registers 594, 597, 600, 603, 606, 609, 612 and 617 hold words zero to seven of `q`. -/
def tailWords (σ : Shape) (q : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 617,u (Fixed.word q 7))::(σ.reg 612,u (Fixed.word q 6))::(σ.reg 609,u (Fixed.word q 5))::
    (σ.reg 606,u (Fixed.word q 4))::(σ.reg 603,u (Fixed.word q 3))::(σ.reg 600,u (Fixed.word q 2))::
    (σ.reg 597,u (Fixed.word q 1))::(σ.reg 594,u (Fixed.word q 0))::ρ

/-- Registers on arrival at 692: the test of the discarded bits above the shifted words. -/
def tailShift (σ : Shape) (p : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 620,exact (u (Fixed.word p 0)) (u (Fixed.word p 1)))::tailWords σ (p / 2^36) ρ

/-- The entries of `tailShift` above the older registers. -/
def shiftWords (σ : Shape) (p : ℕ) : SymRegs := tailShift σ p []

/-- Instructions 663 to 691 leave the eight low words of `p / 2^36` and the test of the
36 discarded bits. -/
theorem tailShiftRun (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hp : p / 2^256 < 2^64)
    (hρ : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true)
        (hs : Abs s (σ.pc 663) (tailProduct σ p ρ)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z (σ.pc 692) (tailShift σ p ρ) := by
  shapes σ <;>
  · have r : Reach P t W M N s (σ.pc 663) _ := ⟨s,Lane.nil s,hs⟩
    iterate 29 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    obtain ⟨z,l,hz⟩ := r
    exact ⟨z,l,keep (A := shiftWords σ p) hz ⟨rfl,congrArg some (crown_top hp),
      congrArg some (join_word p 6),
      congrArg some (join_word p 5),congrArg some (join_word p 4),
      congrArg some (join_word p 3),congrArg some (join_word p 2),
      congrArg some (join_word p 1),congrArg some (join_word p 0),trivial⟩ 39 rfl rfl hρ⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
