import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterEnter

/-!
# Instructions 68 to 109 of white_kernel

The five unrolled Taylor steps of the binary64 filter leave the words `horn l h 5` in
registers 100 and 104. They are the steps of the filter in decision_first_kernel at
other lines and registers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {d b p l h : ℕ} {sh : ℕ}

/-- Registers after `n` Taylor steps, with the lower word in `x` and the upper in `y`. -/
def steps (x y n l h d b p : ℕ) (ρ : SymRegs) : SymRegs :=
  (66,u 0x3ff0000000000000)::(x,u (horn l h n).1)::(y,u (horn l h n).2)::base l h d b p ρ

/-- Registers after the five Taylor steps. -/
def powers (l h d b p : ℕ) (ρ : SymRegs) : SymRegs := steps 100 104 5 l h d b p ρ

/-- The Taylor step with index 5. -/
theorem taylor5 (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 68 (base l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 78 (steps 67 72 1 l h d b p ρ) := by
  have r : Reach P t R M N s 68 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 63) (ws := [4540784214963712229])
    (v := 4540784214963712229) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 64)
    (ws := [h,coeffUp 5]) (v := mulUp h 5) (f.up 5 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 65)
    (ws := [mulUp h 5]) (v := negUp h 5) (f.upNeg 5 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 66) (ws := [0x3ff0000000000000])
    (v := 0x3ff0000000000000) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 67)
    (ws := [negUp h 5,(horn l h 0).2,0x3ff0000000000000]) (v := (horn l h 1).1)
    (f.horner 1 (by decide)).1 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 68) (ws := [4540784214963712219])
    (v := 4540784214963712219) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 69)
    (ws := [l,coeffDown 5]) (v := mulDown l 5) (f.down 5 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 70)
    (ws := [mulDown l 5]) (v := negDown l 5) (f.downNeg 5 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 71) (ws := [0])
    (v := 0) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 72)
    (ws := [negDown l 5,(horn l h 0).1,0x3ff0000000000000]) (v := (horn l h 1).2)
    (f.horner 1 (by decide)).2 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 0).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz
    [(66,u 0x3ff0000000000000),(67,u (horn l h 1).1),(72,u (horn l h 1).2),
      (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- The Taylor step with index 4. -/
theorem taylor4 (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 78 (steps 67 72 1 l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 86 (steps 76 80 2 l h d b p ρ) := by
  have r : Reach P t R M N s 78 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 73) (ws := [4542199062514117918])
    (v := 4542199062514117918) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 74)
    (ws := [h,coeffUp 4]) (v := mulUp h 4) (f.up 4 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 75)
    (ws := [mulUp h 4]) (v := negUp h 4) (f.upNeg 4 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 76)
    (ws := [negUp h 4,(horn l h 1).2,0x3ff0000000000000]) (v := (horn l h 2).1)
    (f.horner 2 (by decide)).1 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 77) (ws := [4542199062514117906])
    (v := 4542199062514117906) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 78)
    (ws := [l,coeffDown 4]) (v := mulDown l 4) (f.down 4 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 79)
    (ws := [mulDown l 4]) (v := negDown l 4) (f.downNeg 4 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 80)
    (ws := [negDown l 4,(horn l h 1).1,0x3ff0000000000000]) (v := (horn l h 2).2)
    (f.horner 2 (by decide)).2 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 1).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz
    [(66,u 0x3ff0000000000000),(76,u (horn l h 2).1),(80,u (horn l h 2).2),
      (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- The Taylor step with index 3. -/
theorem taylor3 (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 86 (steps 76 80 2 l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 94 (steps 84 88 3 l h d b p ρ) := by
  have r : Reach P t R M N s 86 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 81) (ws := [4544344582890812265])
    (v := 4544344582890812265) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 82)
    (ws := [h,coeffUp 3]) (v := mulUp h 3) (f.up 3 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 83)
    (ws := [mulUp h 3]) (v := negUp h 3) (f.upNeg 3 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 84)
    (ws := [negUp h 3,(horn l h 2).2,0x3ff0000000000000]) (v := (horn l h 3).1)
    (f.horner 3 (by decide)).1 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 85) (ws := [4544344582890812257])
    (v := 4544344582890812257) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 86)
    (ws := [l,coeffDown 3]) (v := mulDown l 3) (f.down 3 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 87)
    (ws := [mulDown l 3]) (v := negDown l 3) (f.downNeg 3 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 88)
    (ws := [negDown l 3,(horn l h 2).1,0x3ff0000000000000]) (v := (horn l h 3).2)
    (f.horner 3 (by decide)).2 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 2).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz
    [(66,u 0x3ff0000000000000),(84,u (horn l h 3).1),(88,u (horn l h 3).2),
      (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- The Taylor step with index 2. -/
theorem taylor2 (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 94 (steps 84 88 3 l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 102 (steps 92 96 4 l h d b p ρ) := by
  have r : Reach P t R M N s 94 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 89) (ws := [4546702662141488414])
    (v := 4546702662141488414) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 90)
    (ws := [h,coeffUp 2]) (v := mulUp h 2) (f.up 2 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 91)
    (ws := [mulUp h 2]) (v := negUp h 2) (f.upNeg 2 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 92)
    (ws := [negUp h 2,(horn l h 3).2,0x3ff0000000000000]) (v := (horn l h 4).1)
    (f.horner 4 (by decide)).1 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 93) (ws := [4546702662141488402])
    (v := 4546702662141488402) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 94)
    (ws := [l,coeffDown 2]) (v := mulDown l 2) (f.down 2 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 95)
    (ws := [mulDown l 2]) (v := negDown l 2) (f.downNeg 2 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 96)
    (ws := [negDown l 2,(horn l h 3).1,0x3ff0000000000000]) (v := (horn l h 4).2)
    (f.horner 4 (by decide)).2 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 3).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz
    [(66,u 0x3ff0000000000000),(92,u (horn l h 4).1),(96,u (horn l h 4).2),
      (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- The Taylor step with index 1. -/
theorem taylor1 (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 102 (steps 92 96 4 l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 110 (steps 100 104 5 l h d b p ρ) := by
  have r : Reach P t R M N s 102 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 97) (ws := [4551206261768858910])
    (v := 4551206261768858910) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 98)
    (ws := [h,coeffUp 1]) (v := mulUp h 1) (f.up 1 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 99)
    (ws := [mulUp h 1]) (v := negUp h 1) (f.upNeg 1 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm) (dst := 100)
    (ws := [negUp h 1,(horn l h 4).2,0x3ff0000000000000]) (v := (horn l h 5).1)
    (f.horner 5 (by decide)).1 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 101) (ws := [4551206261768858898])
    (v := 4551206261768858898) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 102)
    (ws := [l,coeffDown 1]) (v := mulDown l 1) (f.down 1 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn) (dst := 103)
    (ws := [mulDown l 1]) (v := negDown l 1) (f.downNeg 1 (by decide) (by decide)) rfl
    (K.get rfl) rfl ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp) (dst := 104)
    (ws := [negDown l 1,(horn l h 4).1,0x3ff0000000000000]) (v := (horn l h 5).2)
    (f.horner 5 (by decide)).2 rfl (K.get rfl) rfl
    ⟨alu_lt _ _ _,(horn_lt l h 4).1,by decide,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz
    [(66,u 0x3ff0000000000000),(100,u (horn l h 5).1),(104,u (horn l h 5).2),
      (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- Instructions 68 to 109 leave the lower and upper Taylor words. -/
theorem taylor (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : Finite l h) (hs : Abs s 68 (base l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 110 (powers l h d b p ρ) := by
  have r : Reach P t R M N s 68 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => taylor5 hc K hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor4 hc K hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor3 hc K hw hl hh hρ f hy
  have r := r.next fun _ hy => taylor2 hc K hw hl hh hρ f hy
  exact r.next fun _ hy => taylor1 hc K hw hl hh hρ f hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
