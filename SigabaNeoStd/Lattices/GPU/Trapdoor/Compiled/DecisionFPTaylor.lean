import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPModel

/-!
# Instructions 579 to 620 of decision_first_kernel

The five unrolled Taylor steps leave the words `horn l h 5` in registers
534 and 538.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor.Double
open SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ : SymRegs} {l h p : ℕ}

/-- Registers that every path of the filter keeps. -/
def base (l h p : ℕ) (ρ : SymRegs) : SymRegs :=
  (495,u 0)::(484,u l)::(490,u h)::(493,u p)::ρ

/-- Registers after `n` Taylor steps, with the lower word in `a` and the upper in `b`. -/
def steps (a b n l h p : ℕ) (ρ : SymRegs) : SymRegs :=
  (500,u 0x3ff0000000000000)::(a,u (horn l h n).1)::(b,u (horn l h n).2)::base l h p ρ

/-- Registers after the five Taylor steps. -/
def powers (l h p : ℕ) (ρ : SymRegs) : SymRegs := steps 534 538 5 l h p ρ

/-- The Taylor step with index 5. -/
theorem taylor5 (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 579 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 589
      (steps 501 506 1 l h p ρ) := by
  have r : Reach P t R M N s 579 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 497) (ws := [0x3f041b2f769cf0e5])
    (v := 0x3f041b2f769cf0e5) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 498)
    (ws := [h,coeffUp 5]) (v := mulUp h 5)
    (f.up 5 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 499)
    (ws := [mulUp h 5]) (v := negUp h 5)
    (f.upNeg 5 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 500) (ws := [0x3ff0000000000000])
    (v := 0x3ff0000000000000) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 501)
    (ws := [negUp h 5,(horn l h 0).2,0x3ff0000000000000])
    (v := (horn l h 1).1)
    ((f.horner 1 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 502) (ws := [0x3f041b2f769cf0db])
    (v := 0x3f041b2f769cf0db) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 503)
    (ws := [l,coeffDown 5]) (v := mulDown l 5)
    (f.down 5 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 504)
    (ws := [mulDown l 5]) (v := negDown l 5)
    (f.downNeg 5 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 505) (ws := [0])
    (v := 0) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 506)
    (ws := [negDown l 5,(horn l h 0).1,0x3ff0000000000000])
    (v := (horn l h 1).2)
    ((f.horner 1 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(500,u 0x3ff0000000000000),(501,u (horn l h 1).1),(506,u (horn l h 1).2),
      (495,u 0),(484,u l),(490,u h),(493,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 4. -/
theorem taylor4 (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 589 (steps 501 506 1 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 597
      (steps 510 514 2 l h p ρ) := by
  have r : Reach P t R M N s 589 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 507) (ws := [0x3f0921fb54442d1e])
    (v := 0x3f0921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 508)
    (ws := [h,coeffUp 4]) (v := mulUp h 4)
    (f.up 4 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 509)
    (ws := [mulUp h 4]) (v := negUp h 4)
    (f.upNeg 4 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 510)
    (ws := [negUp h 4,(horn l h 1).2,0x3ff0000000000000])
    (v := (horn l h 2).1)
    ((f.horner 2 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 511) (ws := [0x3f0921fb54442d12])
    (v := 0x3f0921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 512)
    (ws := [l,coeffDown 4]) (v := mulDown l 4)
    (f.down 4 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 513)
    (ws := [mulDown l 4]) (v := negDown l 4)
    (f.downNeg 4 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 514)
    (ws := [negDown l 4,(horn l h 1).1,0x3ff0000000000000])
    (v := (horn l h 2).2)
    ((f.horner 2 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(500,u 0x3ff0000000000000),(510,u (horn l h 2).1),(514,u (horn l h 2).2),
      (495,u 0),(484,u l),(490,u h),(493,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 3. -/
theorem taylor3 (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 597 (steps 510 514 2 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 605
      (steps 518 522 3 l h p ρ) := by
  have r : Reach P t R M N s 597 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 515) (ws := [0x3f10c152382d7369])
    (v := 0x3f10c152382d7369) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 516)
    (ws := [h,coeffUp 3]) (v := mulUp h 3)
    (f.up 3 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 517)
    (ws := [mulUp h 3]) (v := negUp h 3)
    (f.upNeg 3 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 518)
    (ws := [negUp h 3,(horn l h 2).2,0x3ff0000000000000])
    (v := (horn l h 3).1)
    ((f.horner 3 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 519) (ws := [0x3f10c152382d7361])
    (v := 0x3f10c152382d7361) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 520)
    (ws := [l,coeffDown 3]) (v := mulDown l 3)
    (f.down 3 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 521)
    (ws := [mulDown l 3]) (v := negDown l 3)
    (f.downNeg 3 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 522)
    (ws := [negDown l 3,(horn l h 2).1,0x3ff0000000000000])
    (v := (horn l h 3).2)
    ((f.horner 3 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(500,u 0x3ff0000000000000),(518,u (horn l h 3).1),(522,u (horn l h 3).2),
      (495,u 0),(484,u l),(490,u h),(493,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 2. -/
theorem taylor2 (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 605 (steps 518 522 3 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 613
      (steps 526 530 4 l h p ρ) := by
  have r : Reach P t R M N s 605 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 523) (ws := [0x3f1921fb54442d1e])
    (v := 0x3f1921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 524)
    (ws := [h,coeffUp 2]) (v := mulUp h 2)
    (f.up 2 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 525)
    (ws := [mulUp h 2]) (v := negUp h 2)
    (f.upNeg 2 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 526)
    (ws := [negUp h 2,(horn l h 3).2,0x3ff0000000000000])
    (v := (horn l h 4).1)
    ((f.horner 4 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 527) (ws := [0x3f1921fb54442d12])
    (v := 0x3f1921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 528)
    (ws := [l,coeffDown 2]) (v := mulDown l 2)
    (f.down 2 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 529)
    (ws := [mulDown l 2]) (v := negDown l 2)
    (f.downNeg 2 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 530)
    (ws := [negDown l 2,(horn l h 3).1,0x3ff0000000000000])
    (v := (horn l h 4).2)
    ((f.horner 4 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(500,u 0x3ff0000000000000),(526,u (horn l h 4).1),(530,u (horn l h 4).2),
      (495,u 0),(484,u l),(490,u h),(493,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 1. -/
theorem taylor1 (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 613 (steps 526 530 4 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 621
      (steps 534 538 5 l h p ρ) := by
  have r : Reach P t R M N s 613 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 531) (ws := [0x3f2921fb54442d1e])
    (v := 0x3f2921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 532)
    (ws := [h,coeffUp 1]) (v := mulUp h 1)
    (f.up 1 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 533)
    (ws := [mulUp h 1]) (v := negUp h 1)
    (f.upNeg 1 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 534)
    (ws := [negUp h 1,(horn l h 4).2,0x3ff0000000000000])
    (v := (horn l h 5).1)
    ((f.horner 5 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 535) (ws := [0x3f2921fb54442d12])
    (v := 0x3f2921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 536)
    (ws := [l,coeffDown 1]) (v := mulDown l 1)
    (f.down 1 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 537)
    (ws := [mulDown l 1]) (v := negDown l 1)
    (f.downNeg 1 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 538)
    (ws := [negDown l 1,(horn l h 4).1,0x3ff0000000000000])
    (v := (horn l h 5).2)
    ((f.horner 5 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(500,u 0x3ff0000000000000),(534,u (horn l h 5).1),(538,u (horn l h 5).2),
      (495,u 0),(484,u l),(490,u h),(493,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- Instructions 579 to 620 leave the lower and upper Taylor words. -/
theorem taylor (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 484)
    (f : Finite l h) (hs : Abs s 579 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 621 (powers l h p ρ) := by
  have r : Reach P t R M N s 579 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => taylor5 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor4 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor3 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor2 hc hw hl hh hρ f hy
  exact r.next fun _ hy => taylor1 hc hw hl hh hρ f hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
