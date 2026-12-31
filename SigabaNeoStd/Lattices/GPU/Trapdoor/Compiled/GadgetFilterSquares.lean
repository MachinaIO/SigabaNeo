import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterTaylor

/-!
# The squarings and the comparisons of a filter site of gadget_kernel

Instructions 42 to 83 from `main` square each Taylor word fourteen times in its
direction, scale both bounds by the factor `2^(26+b)` of the bucket `b` and compare them
with the coin prefix. The site builds the factor from the bucket register and converts it
once, in the register `base+63`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Entry (held)
open White.Filter (scaledAt Arith amount_lt factor_lt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {b p l h : ℕ}

/-- Registers after the comparison of the scaled upper bound with the prefix: the flag
`e` of the comparison, the converted factor of the bucket and the lower Taylor word,
above the registers that the site reads. -/
def Site.compared (c : Site) (e l h b p : ℕ) : SymRegs :=
  (c.base+66,u e)::(c.base+63,u (cvt 64 (factor b)))::(c.base+41,u (horn l h 5).1)::
    c.inputs l h b p

/-- Instructions 42 to 62 from `main` compare the scaled upper bound with the prefix. -/
theorem upper (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hb : b < 2^32) (hp : p < 2^32) (f : Arith l h b)
    (hs : Abs s (c.main+42) ρ) (live : Live ρ (c.powers l h b p)) :
    Runs P t R M N c s ρ (c.main+63)
      (c.compared (PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p)) l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have cp : Represents false (cvt 32 p) p := cvt_eq hp (hp.trans (by decide))
  have r : Reach P t R M N s (c.main+42) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 0).2,(sq l h 0).2]) (v := (sq l h 1).2)
    (f.fin.squares 1 (by decide)).2 (congrArg Prod.snd (sq_succ l h 0)).symm
    (K.line 42 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 0).2,(sq_lt l h 0).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 1).2,(sq l h 1).2]) (v := (sq l h 2).2)
    (f.fin.squares 2 (by decide)).2 (congrArg Prod.snd (sq_succ l h 1)).symm
    (K.line 43 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 1).2,(sq_lt l h 1).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 2).2,(sq l h 2).2]) (v := (sq l h 3).2)
    (f.fin.squares 3 (by decide)).2 (congrArg Prod.snd (sq_succ l h 2)).symm
    (K.line 44 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 2).2,(sq_lt l h 2).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 3).2,(sq l h 3).2]) (v := (sq l h 4).2)
    (f.fin.squares 4 (by decide)).2 (congrArg Prod.snd (sq_succ l h 3)).symm
    (K.line 45 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 3).2,(sq_lt l h 3).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 4).2,(sq l h 4).2]) (v := (sq l h 5).2)
    (f.fin.squares 5 (by decide)).2 (congrArg Prod.snd (sq_succ l h 4)).symm
    (K.line 46 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 4).2,(sq_lt l h 4).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 5).2,(sq l h 5).2]) (v := (sq l h 6).2)
    (f.fin.squares 6 (by decide)).2 (congrArg Prod.snd (sq_succ l h 5)).symm
    (K.line 47 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 5).2,(sq_lt l h 5).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 6).2,(sq l h 6).2]) (v := (sq l h 7).2)
    (f.fin.squares 7 (by decide)).2 (congrArg Prod.snd (sq_succ l h 6)).symm
    (K.line 48 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 6).2,(sq_lt l h 6).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 7).2,(sq l h 7).2]) (v := (sq l h 8).2)
    (f.fin.squares 8 (by decide)).2 (congrArg Prod.snd (sq_succ l h 7)).symm
    (K.line 49 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 7).2,(sq_lt l h 7).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 8).2,(sq l h 8).2]) (v := (sq l h 9).2)
    (f.fin.squares 9 (by decide)).2 (congrArg Prod.snd (sq_succ l h 8)).symm
    (K.line 50 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 8).2,(sq_lt l h 8).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 9).2,(sq l h 9).2]) (v := (sq l h 10).2)
    (f.fin.squares 10 (by decide)).2 (congrArg Prod.snd (sq_succ l h 9)).symm
    (K.line 51 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 9).2,(sq_lt l h 9).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 10).2,(sq l h 10).2]) (v := (sq l h 11).2)
    (f.fin.squares 11 (by decide)).2 (congrArg Prod.snd (sq_succ l h 10)).symm
    (K.line 52 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 10).2,(sq_lt l h 10).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 11).2,(sq l h 11).2]) (v := (sq l h 12).2)
    (f.fin.squares 12 (by decide)).2 (congrArg Prod.snd (sq_succ l h 11)).symm
    (K.line 53 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 11).2,(sq_lt l h 11).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 12).2,(sq l h 12).2]) (v := (sq l h 13).2)
    (f.fin.squares 13 (by decide)).2 (congrArg Prod.snd (sq_succ l h 12)).symm
    (K.line 54 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 12).2,(sq_lt l h 12).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp)
    (ws := [(sq l h 13).2,(sq l h 13).2]) (v := (sq l h 14).2)
    (f.fin.squares 14 (by decide)).2 (congrArg Prod.snd (sq_succ l h 13)).symm
    (K.line 55 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 13).2,(sq_lt l h 13).2,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [b,26])
    (v := (AluOp.add 32).apply [b,26]) (K.line 56 (by decide) rfl) (by site_src)
    ⟨hb.trans (by decide),by decide,trivial⟩ rfl rfl rfl (amount_lt b)
  have r := r.next fun _ hy => step hy hc hw (ws := [1]) (v := 1)
    (K.line 57 (by decide) rfl) (by site_src) ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => step hy hc hw (ws := [1,(AluOp.add 32).apply [b,26]])
    (v := factor b) (K.line 58 (by decide) rfl) (by site_src)
    ⟨by decide,amount_lt b,trivial⟩ rfl rfl rfl (factor_lt b)
  have r := r.next fun _ hy => step hy hc hw (ws := [factor b]) (v := cvt 64 (factor b))
    (K.line 59 (by decide) rfl) (by site_src) ⟨factor_lt b,trivial⟩ rfl f.factor rfl
    (cvt_lt _ _)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn)
    (ws := [(sq l h 14).2,cvt 64 (factor b)]) (v := scaledAt b (sq l h 14).2) f.upper
    rfl (K.line 60 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 14).2,cvt_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [p]) (v := cvt 32 p)
    (K.line 61 (by decide) rfl) (by site_src) ⟨hp.trans (by decide),trivial⟩ rfl
    (cvt_defined cp) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => step hy hc hw (ws := [scaledAt b (sq l h 14).2,cvt 32 p])
    (v := PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p)) (K.line 62 (by decide) rfl)
    (by site_src) ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  exact Runs.of r (by site_live) (by site_frame live)

/-- The scaled upper bound is at most the prefix: reject at instruction 63 from `main`. -/
theorem below (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hs : Abs s (c.main+63) ρ) (live : Live ρ (c.compared 1 l h b p)) :
    Runs P t R M N c s ρ c.exit (c.voted 0) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+63) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => Block.taken hy hc (dest := c.exit) (v := u 1)
    (K.line 63 (by decide) rfl) (by site_look) (by decide)
  exact Runs.of r (by site_live) (by site_frame live)

/-- Registers after the comparison of the scaled lower bound with the next prefix: the
flag `e` of the comparison above the registers that the site reads. -/
def Site.decided (c : Site) (e l h b p : ℕ) : SymRegs := (c.base+84,u e)::c.inputs l h b p

/-- Instructions 63 to 81 from `main` fall through the branch of the upper bound and
compare the scaled lower bound with the next prefix. -/
theorem lower (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hp : p < 2^32) (f : Arith l h b)
    (hs : Abs s (c.main+63) ρ) (live : Live ρ (c.compared 0 l h b p)) :
    Runs P t R M N c s ρ (c.main+82)
      (c.decided (PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p))) l h b p) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have cq : Represents false (cvt 32 (next p)) (next p) :=
    cvt_eq (next_lt p) ((next_lt p).trans (by decide))
  have r : Reach P t R M N s (c.main+63) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => Block.fall hy hc (dest := c.exit)
    (K.line 63 (by decide) rfl) (by site_look)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 0).1,(sq l h 0).1]) (v := (sq l h 1).1)
    (f.fin.squares 1 (by decide)).1 (congrArg Prod.fst (sq_succ l h 0)).symm
    (K.line 64 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 0).1,(sq_lt l h 0).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 1).1,(sq l h 1).1]) (v := (sq l h 2).1)
    (f.fin.squares 2 (by decide)).1 (congrArg Prod.fst (sq_succ l h 1)).symm
    (K.line 65 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 1).1,(sq_lt l h 1).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 2).1,(sq l h 2).1]) (v := (sq l h 3).1)
    (f.fin.squares 3 (by decide)).1 (congrArg Prod.fst (sq_succ l h 2)).symm
    (K.line 66 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 2).1,(sq_lt l h 2).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 3).1,(sq l h 3).1]) (v := (sq l h 4).1)
    (f.fin.squares 4 (by decide)).1 (congrArg Prod.fst (sq_succ l h 3)).symm
    (K.line 67 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 3).1,(sq_lt l h 3).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 4).1,(sq l h 4).1]) (v := (sq l h 5).1)
    (f.fin.squares 5 (by decide)).1 (congrArg Prod.fst (sq_succ l h 4)).symm
    (K.line 68 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 4).1,(sq_lt l h 4).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 5).1,(sq l h 5).1]) (v := (sq l h 6).1)
    (f.fin.squares 6 (by decide)).1 (congrArg Prod.fst (sq_succ l h 5)).symm
    (K.line 69 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 5).1,(sq_lt l h 5).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 6).1,(sq l h 6).1]) (v := (sq l h 7).1)
    (f.fin.squares 7 (by decide)).1 (congrArg Prod.fst (sq_succ l h 6)).symm
    (K.line 70 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 6).1,(sq_lt l h 6).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 7).1,(sq l h 7).1]) (v := (sq l h 8).1)
    (f.fin.squares 8 (by decide)).1 (congrArg Prod.fst (sq_succ l h 7)).symm
    (K.line 71 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 7).1,(sq_lt l h 7).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 8).1,(sq l h 8).1]) (v := (sq l h 9).1)
    (f.fin.squares 9 (by decide)).1 (congrArg Prod.fst (sq_succ l h 8)).symm
    (K.line 72 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 8).1,(sq_lt l h 8).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 9).1,(sq l h 9).1]) (v := (sq l h 10).1)
    (f.fin.squares 10 (by decide)).1 (congrArg Prod.fst (sq_succ l h 9)).symm
    (K.line 73 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 9).1,(sq_lt l h 9).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 10).1,(sq l h 10).1]) (v := (sq l h 11).1)
    (f.fin.squares 11 (by decide)).1 (congrArg Prod.fst (sq_succ l h 10)).symm
    (K.line 74 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 10).1,(sq_lt l h 10).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 11).1,(sq l h 11).1]) (v := (sq l h 12).1)
    (f.fin.squares 12 (by decide)).1 (congrArg Prod.fst (sq_succ l h 11)).symm
    (K.line 75 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 11).1,(sq_lt l h 11).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 12).1,(sq l h 12).1]) (v := (sq l h 13).1)
    (f.fin.squares 13 (by decide)).1 (congrArg Prod.fst (sq_succ l h 12)).symm
    (K.line 76 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 12).1,(sq_lt l h 12).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm)
    (ws := [(sq l h 13).1,(sq l h 13).1]) (v := (sq l h 14).1)
    (f.fin.squares 14 (by decide)).1 (congrArg Prod.fst (sq_succ l h 13)).symm
    (K.line 77 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 13).1,(sq_lt l h 13).1,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (ws := [p,1]) (v := next p)
    (K.line 78 (by decide) rfl) (by site_src) ⟨hp.trans (by decide),by decide,trivial⟩
    rfl rfl rfl ((next_lt p).trans (by decide))
  have r := r.next fun _ hy => step hy hc hw (ws := [next p]) (v := cvt 32 (next p))
    (K.line 79 (by decide) rfl) (by site_src) ⟨(next_lt p).trans (by decide),trivial⟩ rfl
    (cvt_defined cq) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn)
    (ws := [(sq l h 14).1,cvt 64 (factor b)]) (v := scaledAt b (sq l h 14).1) f.lower
    rfl (K.line 80 (by decide) rfl) (by site_src)
    ⟨(sq_lt l h 14).1,cvt_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw
    (ws := [scaledAt b (sq l h 14).1,cvt 32 (next p)])
    (v := PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p))) (K.line 81 (by decide) rfl)
    (by site_src) ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  exact Runs.of r (by site_live) (by site_frame live)

/-- Instructions 82 and 83 from `main` select the outcome: 1 when the scaled lower bound
exceeds the next prefix and 2 otherwise. -/
theorem select {e : ℕ} (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (he : e = 0 ∨ e = 1)
    (hs : Abs s (c.main+82) ρ) (live : Live ρ (c.decided e l h b p)) :
    Runs P t R M N c s ρ c.exit (c.voted (if e = 1 then 1 else 2)) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := F
  have r : Reach P t R M N s (c.main+82) _ := ⟨s,Lane.nil s,held hs live⟩
  have r := r.next fun _ hy => step hy hc hw (ws := [1,2,e])
    (v := if e = 1 then 1 else 2) (K.line 82 (by decide) rfl) (by site_src)
    ⟨by decide,by decide,by rcases he with rfl | rfl <;> decide,trivial⟩ rfl rfl
    (by rcases he with rfl | rfl <;> rfl) (by split <;> decide)
  have r := r.next fun _ hy => Block.branch hy hc (dest := c.exit) (g := none)
    (K.line 83 (by decide) rfl) rfl
  exact Runs.of r (by site_live) (by site_frame live)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
