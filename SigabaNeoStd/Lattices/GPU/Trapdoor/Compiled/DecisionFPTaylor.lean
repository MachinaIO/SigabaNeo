import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPModel

/-!
# Instructions 882 to 923 of decision_first_kernel

The five unrolled Taylor steps leave the words `horn l h 5` in registers
808 and 812.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor.Double
open SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ : SymRegs} {l h p : ℕ}

/-- Registers that every path of the filter keeps. -/
def base (l h p : ℕ) (ρ : SymRegs) : SymRegs :=
  (769,u 0)::(758,u l)::(764,u h)::(767,u p)::ρ

/-- Registers after `n` Taylor steps, with the lower word in `a` and the upper in `b`. -/
def steps (a b n l h p : ℕ) (ρ : SymRegs) : SymRegs :=
  (774,u 0x3ff0000000000000)::(a,u (horn l h n).1)::(b,u (horn l h n).2)::base l h p ρ

/-- Registers after the five Taylor steps. -/
def powers (l h p : ℕ) (ρ : SymRegs) : SymRegs := steps 808 812 5 l h p ρ

/-- The Taylor step with index 5. -/
theorem taylor5 (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 882 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 892
      (steps 775 780 1 l h p ρ) := by
  have r : Reach P t R M N s 882 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 771) (ws := [0x3f041b2f769cf0e5])
    (v := 0x3f041b2f769cf0e5) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 772)
    (ws := [h,coeffUp 5]) (v := mulUp h 5)
    (f.up 5 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 773)
    (ws := [mulUp h 5]) (v := negUp h 5)
    (f.upNeg 5 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 774) (ws := [0x3ff0000000000000])
    (v := 0x3ff0000000000000) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 775)
    (ws := [negUp h 5,(horn l h 0).2,0x3ff0000000000000])
    (v := (horn l h 1).1)
    ((f.horner 1 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 776) (ws := [0x3f041b2f769cf0db])
    (v := 0x3f041b2f769cf0db) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 777)
    (ws := [l,coeffDown 5]) (v := mulDown l 5)
    (f.down 5 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 778)
    (ws := [mulDown l 5]) (v := negDown l 5)
    (f.downNeg 5 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 779) (ws := [0])
    (v := 0) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 780)
    (ws := [negDown l 5,(horn l h 0).1,0x3ff0000000000000])
    (v := (horn l h 1).2)
    ((f.horner 1 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(774,u 0x3ff0000000000000),(775,u (horn l h 1).1),(780,u (horn l h 1).2),
      (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 4. -/
theorem taylor4 (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 892 (steps 775 780 1 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 900
      (steps 784 788 2 l h p ρ) := by
  have r : Reach P t R M N s 892 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 781) (ws := [0x3f0921fb54442d1e])
    (v := 0x3f0921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 782)
    (ws := [h,coeffUp 4]) (v := mulUp h 4)
    (f.up 4 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 783)
    (ws := [mulUp h 4]) (v := negUp h 4)
    (f.upNeg 4 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 784)
    (ws := [negUp h 4,(horn l h 1).2,0x3ff0000000000000])
    (v := (horn l h 2).1)
    ((f.horner 2 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 785) (ws := [0x3f0921fb54442d12])
    (v := 0x3f0921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 786)
    (ws := [l,coeffDown 4]) (v := mulDown l 4)
    (f.down 4 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 787)
    (ws := [mulDown l 4]) (v := negDown l 4)
    (f.downNeg 4 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 788)
    (ws := [negDown l 4,(horn l h 1).1,0x3ff0000000000000])
    (v := (horn l h 2).2)
    ((f.horner 2 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(774,u 0x3ff0000000000000),(784,u (horn l h 2).1),(788,u (horn l h 2).2),
      (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 3. -/
theorem taylor3 (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 900 (steps 784 788 2 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 908
      (steps 792 796 3 l h p ρ) := by
  have r : Reach P t R M N s 900 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 789) (ws := [0x3f10c152382d7369])
    (v := 0x3f10c152382d7369) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 790)
    (ws := [h,coeffUp 3]) (v := mulUp h 3)
    (f.up 3 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 791)
    (ws := [mulUp h 3]) (v := negUp h 3)
    (f.upNeg 3 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 792)
    (ws := [negUp h 3,(horn l h 2).2,0x3ff0000000000000])
    (v := (horn l h 3).1)
    ((f.horner 3 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 793) (ws := [0x3f10c152382d7361])
    (v := 0x3f10c152382d7361) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 794)
    (ws := [l,coeffDown 3]) (v := mulDown l 3)
    (f.down 3 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 795)
    (ws := [mulDown l 3]) (v := negDown l 3)
    (f.downNeg 3 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 796)
    (ws := [negDown l 3,(horn l h 2).1,0x3ff0000000000000])
    (v := (horn l h 3).2)
    ((f.horner 3 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(774,u 0x3ff0000000000000),(792,u (horn l h 3).1),(796,u (horn l h 3).2),
      (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 2. -/
theorem taylor2 (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 908 (steps 792 796 3 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 916
      (steps 800 804 4 l h p ρ) := by
  have r : Reach P t R M N s 908 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 797) (ws := [0x3f1921fb54442d1e])
    (v := 0x3f1921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 798)
    (ws := [h,coeffUp 2]) (v := mulUp h 2)
    (f.up 2 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 799)
    (ws := [mulUp h 2]) (v := negUp h 2)
    (f.upNeg 2 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 800)
    (ws := [negUp h 2,(horn l h 3).2,0x3ff0000000000000])
    (v := (horn l h 4).1)
    ((f.horner 4 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 801) (ws := [0x3f1921fb54442d12])
    (v := 0x3f1921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 802)
    (ws := [l,coeffDown 2]) (v := mulDown l 2)
    (f.down 2 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 803)
    (ws := [mulDown l 2]) (v := negDown l 2)
    (f.downNeg 2 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 804)
    (ws := [negDown l 2,(horn l h 3).1,0x3ff0000000000000])
    (v := (horn l h 4).2)
    ((f.horner 4 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(774,u 0x3ff0000000000000),(800,u (horn l h 4).1),(804,u (horn l h 4).2),
      (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The Taylor step with index 1. -/
theorem taylor1 (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 916 (steps 800 804 4 l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 924
      (steps 808 812 5 l h p ρ) := by
  have r : Reach P t R M N s 916 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 805) (ws := [0x3f2921fb54442d1e])
    (v := 0x3f2921fb54442d1e) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 806)
    (ws := [h,coeffUp 1]) (v := mulUp h 1)
    (f.up 1 (by decide) (by decide)) rfl rfl rfl
    ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 807)
    (ws := [mulUp h 1]) (v := negUp h 1)
    (f.upNeg 1 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 808)
    (ws := [negUp h 1,(horn l h 4).2,0x3ff0000000000000])
    (v := (horn l h 5).1)
    ((f.horner 5 (by decide)).1) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 809) (ws := [0x3f2921fb54442d12])
    (v := 0x3f2921fb54442d12) rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 810)
    (ws := [l,coeffDown 1]) (v := mulDown l 1)
    (f.down 1 (by decide) (by decide)) rfl rfl rfl
    ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 811)
    (ws := [mulDown l 1]) (v := negDown l 1)
    (f.downNeg 1 (by decide) (by decide)) rfl rfl rfl
    ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 812)
    (ws := [negDown l 1,(horn l h 4).1,0x3ff0000000000000])
    (v := (horn l h 5).2)
    ((f.horner 5 (by decide)).2) rfl rfl rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz
    [(774,u 0x3ff0000000000000),(808,u (horn l h 5).1),(812,u (horn l h 5).2),
      (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- Instructions 882 to 923 leave the lower and upper Taylor words. -/
theorem taylor (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758)
    (f : Finite l h) (hs : Abs s 882 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 924 (powers l h p ρ) := by
  have r : Reach P t R M N s 882 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => taylor5 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor4 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor3 hc hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor2 hc hw hl hh hρ f hy
  exact r.next fun _ hy => taylor1 hc hw hl hh hρ f hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
