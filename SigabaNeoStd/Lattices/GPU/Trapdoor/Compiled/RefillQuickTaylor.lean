import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillParams

/-!
# Instructions 1033 to 1074 of decision_refill_kernel

The binary64 filter of the refill kernel has the instructions of the filter in
decision_first_kernel at other lines and registers. This file holds the frame
rule for registers below 832 and the five unrolled Taylor steps, which leave
the words `horn l h 5` in registers 885 and 889.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor.Double
open SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {σ : Shape} {radix width : ℕ} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ τ : SymRegs} {l h c : ℕ}

/-- Registers below 832 are untouched by instructions 1014 to 1116. -/
def Keep (σ : Shape) (τ ρ : SymRegs) := ∀ r v, r < (σ.reg 832) → look ρ r = some v → look τ r = some
    v

theorem Keep.nil (ρ : SymRegs) : Keep σ ρ ρ := fun _ _ _ h => h

theorem Keep.cons {d : ℕ} {w : UInt64} (hd : (σ.reg 832) ≤ d) (h : Keep σ τ ρ) :
    Keep σ ((d,w)::τ) ρ := by
  intro r v hr k
  have ne : Nat.beq d r = false := by
    cases e : Nat.beq d r
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [look,ne]
  exact h r v hr k

/-- Keep the listed live registers and the untouched low registers. -/
theorem trim {pc : ℕ} {y : Thread} (hy : Abs y pc τ) (live : SymRegs) (hl : Live τ live)
    (hf : Keep σ τ ρ) (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) : Abs y pc (live ++ ρ) := by
  refine hy.sub ?_
  induction live with
  | nil =>
    intro r v k
    obtain ⟨a,ha,rfl⟩ := look_mem k
    exact hf _ v (hρ a ha) k
  | cons a rest ih =>
    obtain ⟨b,x⟩ := a
    intro r v k
    change look ((b,x)::(rest ++ ρ)) r = some v at k
    unfold look at k
    cases e : Nat.beq b r <;> rw [e] at k
    · exact ih hl.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      exact hl.1

/-- Discharge `Keep` for a register list built by instructions 1014 to 1116. -/
macro "quick_keep" : tactic =>
  `(tactic| repeat (first | exact Keep.nil _ | refine Keep.cons (Nat.le_of_ble_eq_true rfl) ?_))

/-- The first coin word in register 830 is below the written registers. -/
theorem low {c : ℕ} (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) : ∀ a ∈ (σ.reg 830,u c)::ρ, a.1 < (σ.reg 832)
    := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · cases σ <;> first | exact (by decide : (830:ℕ) < 832) | exact (by decide : (900:ℕ) < 902)
  · exact hρ a ha

/-- Registers that every path of the filter keeps: the cleared outcome, the two
endpoint words, the coin prefix and the first coin word. -/
def base (σ : Shape) (l h c : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 846,u 0)::(σ.reg 836,u l)::(σ.reg 842,u h)::(σ.reg 844,u (c / 2^38))::(σ.reg 830,u c)::ρ

/-- Registers after `n` Taylor steps, with the lower word in `a` and the upper in `b`. -/
def steps (σ : Shape) (a b n l h c : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 851,u 0x3ff0000000000000)::(a,u (horn l h n).1)::(b,u (horn l h n).2)::base σ l h c ρ

/-- Registers after the five Taylor steps. -/
def powers (σ : Shape) (l h c : ℕ) (ρ : SymRegs) : SymRegs := steps σ (σ.reg 885) (σ.reg 889) 5 l h
    c ρ

/-- The Taylor step with index 5. -/
theorem taylor5 (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1033) (base σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1043)
      (steps σ (σ.reg 852) (σ.reg 857) 1 l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1033) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 848) (ws := [4540784214963712229])
      (v := 4540784214963712229) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 849)
      (ws := [h,coeffUp 5]) (v := mulUp h 5)
      (f.up 5 (by decide) (by decide)) rfl rfl rfl
      ⟨hh,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 850)
      (ws := [mulUp h 5]) (v := negUp h 5)
      (f.upNeg 5 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 851) (ws := [0x3ff0000000000000])
      (v := 0x3ff0000000000000) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := σ.reg 852)
      (ws := [negUp h 5,(horn l h 0).2,0x3ff0000000000000])
      (v := (horn l h 1).1)
      ((f.horner 1 (by decide)).1) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 0).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 853) (ws := [4540784214963712219])
      (v := 4540784214963712219) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 854)
      (ws := [l,coeffDown 5]) (v := mulDown l 5)
      (f.down 5 (by decide) (by decide)) rfl rfl rfl
      ⟨hl,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 855)
      (ws := [mulDown l 5]) (v := negDown l 5)
      (f.downNeg 5 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 856) (ws := [0])
      (v := 0) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := σ.reg 857)
      (ws := [negDown l 5,(horn l h 0).1,0x3ff0000000000000])
      (v := (horn l h 1).2)
      ((f.horner 1 (by decide)).2) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 0).1,by decide,trivial⟩ rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz
      [(σ.reg 851,u 0x3ff0000000000000),(σ.reg 852,u (horn l h 1).1),(σ.reg 857,u (horn l h 1).2),
        (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- The Taylor step with index 4. -/
theorem taylor4 (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1043) (steps σ (σ.reg 852) (σ.reg 857) 1 l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1051)
      (steps σ (σ.reg 861) (σ.reg 865) 2 l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1043) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 858) (ws := [4542199062514117918])
      (v := 4542199062514117918) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 859)
      (ws := [h,coeffUp 4]) (v := mulUp h 4)
      (f.up 4 (by decide) (by decide)) rfl rfl rfl
      ⟨hh,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 860)
      (ws := [mulUp h 4]) (v := negUp h 4)
      (f.upNeg 4 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := σ.reg 861)
      (ws := [negUp h 4,(horn l h 1).2,0x3ff0000000000000])
      (v := (horn l h 2).1)
      ((f.horner 2 (by decide)).1) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 1).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 862) (ws := [4542199062514117906])
      (v := 4542199062514117906) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 863)
      (ws := [l,coeffDown 4]) (v := mulDown l 4)
      (f.down 4 (by decide) (by decide)) rfl rfl rfl
      ⟨hl,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 864)
      (ws := [mulDown l 4]) (v := negDown l 4)
      (f.downNeg 4 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := σ.reg 865)
      (ws := [negDown l 4,(horn l h 1).1,0x3ff0000000000000])
      (v := (horn l h 2).2)
      ((f.horner 2 (by decide)).2) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 1).1,by decide,trivial⟩ rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz
      [(σ.reg 851,u 0x3ff0000000000000),(σ.reg 861,u (horn l h 2).1),(σ.reg 865,u (horn l h 2).2),
        (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- The Taylor step with index 3. -/
theorem taylor3 (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1051) (steps σ (σ.reg 861) (σ.reg 865) 2 l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1059)
      (steps σ (σ.reg 869) (σ.reg 873) 3 l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1051) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 866) (ws := [4544344582890812265])
      (v := 4544344582890812265) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 867)
      (ws := [h,coeffUp 3]) (v := mulUp h 3)
      (f.up 3 (by decide) (by decide)) rfl rfl rfl
      ⟨hh,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 868)
      (ws := [mulUp h 3]) (v := negUp h 3)
      (f.upNeg 3 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := σ.reg 869)
      (ws := [negUp h 3,(horn l h 2).2,0x3ff0000000000000])
      (v := (horn l h 3).1)
      ((f.horner 3 (by decide)).1) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 2).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 870) (ws := [4544344582890812257])
      (v := 4544344582890812257) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 871)
      (ws := [l,coeffDown 3]) (v := mulDown l 3)
      (f.down 3 (by decide) (by decide)) rfl rfl rfl
      ⟨hl,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 872)
      (ws := [mulDown l 3]) (v := negDown l 3)
      (f.downNeg 3 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := σ.reg 873)
      (ws := [negDown l 3,(horn l h 2).1,0x3ff0000000000000])
      (v := (horn l h 3).2)
      ((f.horner 3 (by decide)).2) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 2).1,by decide,trivial⟩ rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz
      [(σ.reg 851,u 0x3ff0000000000000),(σ.reg 869,u (horn l h 3).1),(σ.reg 873,u (horn l h 3).2),
        (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- The Taylor step with index 2. -/
theorem taylor2 (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1059) (steps σ (σ.reg 869) (σ.reg 873) 3 l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1067)
      (steps σ (σ.reg 877) (σ.reg 881) 4 l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1059) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 874) (ws := [4546702662141488414])
      (v := 4546702662141488414) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 875)
      (ws := [h,coeffUp 2]) (v := mulUp h 2)
      (f.up 2 (by decide) (by decide)) rfl rfl rfl
      ⟨hh,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 876)
      (ws := [mulUp h 2]) (v := negUp h 2)
      (f.upNeg 2 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := σ.reg 877)
      (ws := [negUp h 2,(horn l h 3).2,0x3ff0000000000000])
      (v := (horn l h 4).1)
      ((f.horner 4 (by decide)).1) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 3).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 878) (ws := [4546702662141488402])
      (v := 4546702662141488402) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 879)
      (ws := [l,coeffDown 2]) (v := mulDown l 2)
      (f.down 2 (by decide) (by decide)) rfl rfl rfl
      ⟨hl,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 880)
      (ws := [mulDown l 2]) (v := negDown l 2)
      (f.downNeg 2 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := σ.reg 881)
      (ws := [negDown l 2,(horn l h 3).1,0x3ff0000000000000])
      (v := (horn l h 4).2)
      ((f.horner 4 (by decide)).2) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 3).1,by decide,trivial⟩ rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz
      [(σ.reg 851,u 0x3ff0000000000000),(σ.reg 877,u (horn l h 4).1),(σ.reg 881,u (horn l h 4).2),
        (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- The Taylor step with index 1. -/
theorem taylor1 (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1067) (steps σ (σ.reg 877) (σ.reg 881) 4 l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1075)
      (steps σ (σ.reg 885) (σ.reg 889) 5 l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1067) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 882) (ws := [4551206261768858910])
      (v := 4551206261768858910) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 883)
      (ws := [h,coeffUp 1]) (v := mulUp h 1)
      (f.up 1 (by decide) (by decide)) rfl rfl rfl
      ⟨hh,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 884)
      (ws := [mulUp h 1]) (v := negUp h 1)
      (f.upNeg 1 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := σ.reg 885)
      (ws := [negUp h 1,(horn l h 4).2,0x3ff0000000000000])
      (v := (horn l h 5).1)
      ((f.horner 5 (by decide)).1) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 4).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 886) (ws := [4551206261768858898])
      (v := 4551206261768858898) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 887)
      (ws := [l,coeffDown 1]) (v := mulDown l 1)
      (f.down 1 (by decide) (by decide)) rfl rfl rfl
      ⟨hl,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := σ.reg 888)
      (ws := [mulDown l 1]) (v := negDown l 1)
      (f.downNeg 1 (by decide) (by decide)) rfl rfl rfl
      ⟨alu_lt _ _ _,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := σ.reg 889)
      (ws := [negDown l 1,(horn l h 4).1,0x3ff0000000000000])
      (v := (horn l h 5).2)
      ((f.horner 5 (by decide)).2) rfl rfl rfl
      ⟨alu_lt _ _ _,(horn_lt l h 4).1,by decide,trivial⟩ rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz
      [(σ.reg 851,u 0x3ff0000000000000),(σ.reg 885,u (horn l h 5).1),(σ.reg 889,u (horn l h 5).2),
        (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- Instructions 1033 to 1074 leave the lower and upper Taylor words. -/
theorem taylor (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (f : Finite l h) (hs : Abs s (σ.pc 1033) (base σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1075) (powers σ l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1033) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => taylor5 hc hw hl hh hρ f hy
    have r := r.next fun _ hy => taylor4 hc hw hl hh hρ f hy
    have r := r.next fun _ hy => taylor3 hc hw hl hh hρ f hy
    have r := r.next fun _ hy => taylor2 hc hw hl hh hρ f hy
    exact r.next fun _ hy => taylor1 hc hw hl hh hρ f hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
