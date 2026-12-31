import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterEnter

/-!
# The Taylor steps of a filter site of gadget_kernel

The first 42 instructions from `main` are the five unrolled Taylor steps of
`Double.PTX.test`. They leave the words `horn l h 5` in the registers `base+41` and
`base+45`. They are the steps of the filter in white_kernel at the lines and registers of
a site.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Entry (held)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {b p l h : ℕ}

/-- Registers after `n` Taylor steps, with the lower word in `x` and the upper in `y`,
above the registers that the site reads. -/
def Site.taylor (c : Site) (x y n l h b p : ℕ) : SymRegs :=
  (c.base+7,u 0x3ff0000000000000)::(x,u (horn l h n).1)::(y,u (horn l h n).2)::
    c.inputs l h b p

/-- Registers after the five Taylor steps. -/
def Site.powers (c : Site) (l h b p : ℕ) : SymRegs :=
  c.taylor (c.base+41) (c.base+45) 5 l h b p

/-- The Taylor step with index 5. -/
theorem taylor5 (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s c.main ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ (c.main+10)
      (c.taylor (c.base+8) (c.base+13) 1 l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s c.main _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [4540784214963712229])
    (v := 4540784214963712229) (K.line 0 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [h,coeffUp 5]) (v := mulUp h 5) (f.up 5 (by decide) (by decide)) rfl
    (K.line 1 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulUp h 5]) (v := negUp h 5) (f.upNeg 5 (by decide) (by decide)) rfl
    (K.line 2 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [0x3ff0000000000000])
    (v := 0x3ff0000000000000) (K.line 3 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm)
    (ws := [negUp h 5,(horn l h 0).2,0x3ff0000000000000]) (v := (horn l h 1).1)
    (f.horner 1 (by decide)).1 rfl (K.line 4 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 0).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [4540784214963712219])
    (v := 4540784214963712219) (K.line 5 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [l,coeffDown 5]) (v := mulDown l 5) (f.down 5 (by decide) (by decide)) rfl
    (K.line 6 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulDown l 5]) (v := negDown l 5) (f.downNeg 5 (by decide) (by decide)) rfl
    (K.line 7 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [0])
    (v := 0) (K.line 8 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp)
    (ws := [negDown l 5,(horn l h 0).1,0x3ff0000000000000]) (v := (horn l h 1).2)
    (f.horner 1 (by decide)).2 rfl (K.line 9 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 0).1,by decide,trivial⟩ rfl
  exact Runs.of r (by site_live) (by site_frame live)

/-- The Taylor step with index 4. -/
theorem taylor4 (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s (c.main+10) ρ) (live : Live ρ (c.taylor (c.base+8) (c.base+13) 1 l h b p)) :
    Runs P t R M N c s ρ (c.main+18)
      (c.taylor (c.base+17) (c.base+21) 2 l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+10) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [4542199062514117918])
    (v := 4542199062514117918) (K.line 10 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [h,coeffUp 4]) (v := mulUp h 4) (f.up 4 (by decide) (by decide)) rfl
    (K.line 11 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulUp h 4]) (v := negUp h 4) (f.upNeg 4 (by decide) (by decide)) rfl
    (K.line 12 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm)
    (ws := [negUp h 4,(horn l h 1).2,0x3ff0000000000000]) (v := (horn l h 2).1)
    (f.horner 2 (by decide)).1 rfl (K.line 13 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 1).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [4542199062514117906])
    (v := 4542199062514117906) (K.line 14 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [l,coeffDown 4]) (v := mulDown l 4) (f.down 4 (by decide) (by decide)) rfl
    (K.line 15 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulDown l 4]) (v := negDown l 4) (f.downNeg 4 (by decide) (by decide)) rfl
    (K.line 16 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp)
    (ws := [negDown l 4,(horn l h 1).1,0x3ff0000000000000]) (v := (horn l h 2).2)
    (f.horner 2 (by decide)).2 rfl (K.line 17 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 1).1,by decide,trivial⟩ rfl
  exact Runs.of r (by site_live) (by site_frame live)

/-- The Taylor step with index 3. -/
theorem taylor3 (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s (c.main+18) ρ) (live : Live ρ (c.taylor (c.base+17) (c.base+21) 2 l h b p)) :
    Runs P t R M N c s ρ (c.main+26)
      (c.taylor (c.base+25) (c.base+29) 3 l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+18) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [4544344582890812265])
    (v := 4544344582890812265) (K.line 18 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [h,coeffUp 3]) (v := mulUp h 3) (f.up 3 (by decide) (by decide)) rfl
    (K.line 19 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulUp h 3]) (v := negUp h 3) (f.upNeg 3 (by decide) (by decide)) rfl
    (K.line 20 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm)
    (ws := [negUp h 3,(horn l h 2).2,0x3ff0000000000000]) (v := (horn l h 3).1)
    (f.horner 3 (by decide)).1 rfl (K.line 21 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 2).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [4544344582890812257])
    (v := 4544344582890812257) (K.line 22 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [l,coeffDown 3]) (v := mulDown l 3) (f.down 3 (by decide) (by decide)) rfl
    (K.line 23 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulDown l 3]) (v := negDown l 3) (f.downNeg 3 (by decide) (by decide)) rfl
    (K.line 24 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp)
    (ws := [negDown l 3,(horn l h 2).1,0x3ff0000000000000]) (v := (horn l h 3).2)
    (f.horner 3 (by decide)).2 rfl (K.line 25 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 2).1,by decide,trivial⟩ rfl
  exact Runs.of r (by site_live) (by site_frame live)

/-- The Taylor step with index 2. -/
theorem taylor2 (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s (c.main+26) ρ) (live : Live ρ (c.taylor (c.base+25) (c.base+29) 3 l h b p)) :
    Runs P t R M N c s ρ (c.main+34)
      (c.taylor (c.base+33) (c.base+37) 4 l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+26) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [4546702662141488414])
    (v := 4546702662141488414) (K.line 26 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [h,coeffUp 2]) (v := mulUp h 2) (f.up 2 (by decide) (by decide)) rfl
    (K.line 27 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulUp h 2]) (v := negUp h 2) (f.upNeg 2 (by decide) (by decide)) rfl
    (K.line 28 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm)
    (ws := [negUp h 2,(horn l h 3).2,0x3ff0000000000000]) (v := (horn l h 4).1)
    (f.horner 4 (by decide)).1 rfl (K.line 29 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 3).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [4546702662141488402])
    (v := 4546702662141488402) (K.line 30 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [l,coeffDown 2]) (v := mulDown l 2) (f.down 2 (by decide) (by decide)) rfl
    (K.line 31 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulDown l 2]) (v := negDown l 2) (f.downNeg 2 (by decide) (by decide)) rfl
    (K.line 32 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp)
    (ws := [negDown l 2,(horn l h 3).1,0x3ff0000000000000]) (v := (horn l h 4).2)
    (f.horner 4 (by decide)).2 rfl (K.line 33 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 3).1,by decide,trivial⟩ rfl
  exact Runs.of r (by site_live) (by site_frame live)

/-- The Taylor step with index 1. -/
theorem taylor1 (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s (c.main+34) ρ) (live : Live ρ (c.taylor (c.base+33) (c.base+37) 4 l h b p)) :
    Runs P t R M N c s ρ (c.main+42)
      (c.taylor (c.base+41) (c.base+45) 5 l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+34) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [4551206261768858910])
    (v := 4551206261768858910) (K.line 34 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [h,coeffUp 1]) (v := mulUp h 1) (f.up 1 (by decide) (by decide)) rfl
    (K.line 35 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulUp h 1]) (v := negUp h 1) (f.upNeg 1 (by decide) (by decide)) rfl
    (K.line 36 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rm)
    (ws := [negUp h 1,(horn l h 4).2,0x3ff0000000000000]) (v := (horn l h 5).1)
    (f.horner 5 (by decide)).1 rfl (K.line 37 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 4).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [4551206261768858898])
    (v := 4551206261768858898) (K.line 38 (by decide) rfl) (by site_src)
    ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [l,coeffDown 1]) (v := mulDown l 1) (f.down 1 (by decide) (by decide)) rfl
    (K.line 39 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .neg) (m := .rn)
    (ws := [mulDown l 1]) (v := negDown l 1) (f.downNeg 1 (by decide) (by decide)) rfl
    (K.line 40 (by decide) rfl) (by site_src) ⟨alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .fma) (m := .rp)
    (ws := [negDown l 1,(horn l h 4).1,0x3ff0000000000000]) (v := (horn l h 5).2)
    (f.horner 5 (by decide)).2 rfl (K.line 41 (by decide) rfl) (by site_src)
    ⟨alu_lt _ _ _,(horn_lt l h 4).1,by decide,trivial⟩ rfl
  exact Runs.of r (by site_live) (by site_frame live)

/-- The 42 instructions from `main` leave the lower and upper Taylor words. -/
theorem taylor (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (f : Finite l h)
    (hs : Abs s c.main ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ (c.main+42) (c.powers l h b p) := by
  have r := taylor5 (R := R) (M := M) (N := N) K F hc hw hl hh f hs live
  have r := r.next fun _ _ hy lv => taylor4 K F hc hw hl hh f hy lv
  have r := r.next fun _ _ hy lv => taylor3 K F hc hw hl hh f hy lv
  have r := r.next fun _ _ hy lv => taylor2 K F hc hw hl hh f hy lv
  exact r.next fun _ _ hy lv => taylor1 K F hc hw hl hh f hy lv

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
