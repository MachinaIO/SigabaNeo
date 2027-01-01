import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterSite

/-!
# The guards and the predicate of a filter site of gadget_kernel

The first four instructions of a site reject the last bucket and a lower endpoint of at
least 64. The next three send an upper endpoint below 64 to the Taylor steps and decide
any other upper endpoint by the prefix alone, in the last two instructions before the
exit. The exit instruction derives the predicate of the vote from the outcome.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Entry (held)
open White.Filter (eqTest orFlag)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {b p l h v : ℕ}

/-- The exit instruction tests that a 32-bit outcome is not zero. -/
theorem neTest (hv : v < 2^32) :
    (AluOp.setp .ne 32 true).apply [v,0] = if v = 0 then 0 else 1 := by
  unfold AluOp.apply Cmp.on Cmp.test Lachesis.toInt
  simp only [↓reduceIte,bne_iff_ne]
  have hx := Nat.mod_eq_of_lt hv
  split_ifs <;> omega

/-- The last bucket, or a lower endpoint of at least 64, rejects at the fourth guard. -/
theorem reject (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hb : b < 2^32)
    (g : b = 16 ∨ ge64 l = 1) (hs : Abs s c.pc ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ c.exit (c.voted 0) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s c.pc _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [b,16])
    (v := if b = 16 then 1 else 0) (K.guard 0 (by decide) rfl) (by site_src)
    ⟨hb.trans (by decide),by decide,trivial⟩ rfl rfl (eqTest hb (by decide))
    (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (ws := [l,0x4050000000000000])
    (v := ge64 l) (K.guard 1 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl rfl
    rfl (fsetp_lt _ _ _)
  have r := r.next fun _ hy => step hy hc hw (ws := [if b = 16 then 1 else 0,ge64 l])
    (v := 1) (K.guard 2 (by decide) rfl) (by site_src)
    ⟨by split <;> decide,fsetp_lt _ _ _,trivial⟩ rfl rfl
    ((orFlag b l).trans (ite_eq_left g)) (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := c.exit) (v := u 1)
    (K.guard 3 (by decide) rfl) (by site_look) (by decide)
  exact Runs.of r (by site_live) (by site_frame live)

/-- An earlier bucket with a smaller lower endpoint falls through to the test of the
upper endpoint. -/
theorem enter (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hb : b < 2^32)
    (g : ¬(b = 16 ∨ ge64 l = 1)) (hs : Abs s c.pc ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ (c.pc+4) (c.inputs l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s c.pc _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [b,16])
    (v := if b = 16 then 1 else 0) (K.guard 0 (by decide) rfl) (by site_src)
    ⟨hb.trans (by decide),by decide,trivial⟩ rfl rfl (eqTest hb (by decide))
    (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (ws := [l,0x4050000000000000])
    (v := ge64 l) (K.guard 1 (by decide) rfl) (by site_src) ⟨hl,by decide,trivial⟩ rfl rfl
    rfl (fsetp_lt _ _ _)
  have r := r.next fun _ hy => step hy hc hw (ws := [if b = 16 then 1 else 0,ge64 l])
    (v := 0) (K.guard 2 (by decide) rfl) (by site_src)
    ⟨by split <;> decide,fsetp_lt _ _ _,trivial⟩ rfl rfl
    ((orFlag b l).trans (ite_eq_right g)) (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := c.exit)
    (K.guard 3 (by decide) rfl) (by site_look)
  exact Runs.of r (by site_live) (by site_frame live)

/-- An upper endpoint of at least 64, or an unordered one, decides by the prefix alone. -/
theorem wide (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hh : h < 2^64) (hp : p < 2^32) (w : lt64 h = 0)
    (hs : Abs s (c.pc+4) ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ c.exit (c.voted (if p = 0 then 2 else 0)) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.pc+4) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [h,0x4050000000000000])
    (v := 0) (K.guard 4 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl rfl w
    (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := c.land)
    (K.guard 5 (by decide) rfl) (by site_look)
  have r := r.next fun _ hy => Block.branch hy hc (dest := c.main+84) (g := none)
    (K.guard 6 (by decide) rfl) rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [p,0])
    (v := if p = 0 then 1 else 0) (K.line 84 (by decide) rfl) (by site_src)
    ⟨hp.trans (by decide),by decide,trivial⟩ rfl rfl (zeroTest hp) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (ws := [2,0,if p = 0 then 1 else 0])
    (v := if p = 0 then 2 else 0) (K.line 85 (by decide) rfl) (by site_src)
    ⟨by decide,by decide,by split <;> decide,trivial⟩ rfl rfl (Sum.DecisionFirst.FP.pick p)
    (by split <;> decide)
  exact Runs.of r (by site_live) (by site_frame live)

/-- An upper endpoint below 64 enters the Taylor steps with a cleared outcome. -/
theorem narrow (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hh : h < 2^64) (w : lt64 h = 1)
    (hs : Abs s (c.pc+4) ρ) (live : Live ρ (c.inputs l h b p)) :
    Runs P t R M N c s ρ c.main (c.inputs l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.pc+4) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [h,0x4050000000000000])
    (v := 1) (K.guard 4 (by decide) rfl) (by site_src) ⟨hh,by decide,trivial⟩ rfl rfl w
    (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := c.land) (v := u 1)
    (K.guard 5 (by decide) rfl) (by site_look) (by decide)
  rcases K.2.2 with e | ⟨e,i⟩
  · rw [e] at r
    exact Runs.of r (by site_live) (by site_frame live)
  · have r := r.next fun _ hy => step hy hc hw (ws := [0]) (v := 0) i (by site_src)
      ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    rw [e] at r
    exact Runs.of r (by site_live) (by site_frame live)

/-- The exit instruction leaves the predicate "the outcome is not zero" in the last
register of the site. -/
theorem ballot (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hv : v < 2^32) (hs : Abs s c.exit ρ)
    (live : Live ρ (c.voted v)) : Runs P t R M N c s ρ c.next (c.outcome v) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s c.exit _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [v,0])
    (v := if v = 0 then 0 else 1) (K.line 86 (by decide) rfl) (by site_src)
    ⟨hv.trans (by decide),by decide,trivial⟩ rfl rfl (neTest hv) (by split <;> decide)
  exact Runs.of r (by site_live) (by site_frame live)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
