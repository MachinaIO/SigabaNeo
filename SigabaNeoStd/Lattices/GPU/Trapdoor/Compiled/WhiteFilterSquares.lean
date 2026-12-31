import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterTaylor

/-!
# Instructions 110 to 149 of white_kernel

Fourteen directed squarings of each Taylor word, the scaling by the factor `2^(26+b)`
of the bucket `b` and the two comparisons with the coin prefix. The kernel builds the
factor from the bucket in register 38 and converts it once, in register 122.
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

/-- Registers while the lower word is squared: the converted factor of the bucket and
the lower Taylor word above the kept registers. -/
def lowerRegs (l h d b p : ℕ) (ρ : SymRegs) : SymRegs :=
  (122,u (cvt 64 (factor b)))::(100,u (horn l h 5).1)::base l h d b p ρ

/-- Instructions 110 to 130 compare the scaled upper bound with the prefix. -/
theorem upper (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1) (hb : b < 2^32) (hp : p < 2^32)
    (f : Arith l h b) (hs : Abs s 110 (powers l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 131
      ((125,u (PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p)))::lowerRegs l h d b p ρ) := by
  have cp : Represents false (cvt 32 p) p := cvt_eq hp (hp.trans (by decide))
  have r : Reach P t R M N s 110 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 105)
    (ws := [(sq l h 0).2,(sq l h 0).2]) (v := (sq l h 1).2)
    (f.fin.squares 1 (by decide)).2 (congrArg Prod.snd (sq_succ l h 0)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 0).2,(sq_lt l h 0).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 106)
    (ws := [(sq l h 1).2,(sq l h 1).2]) (v := (sq l h 2).2)
    (f.fin.squares 2 (by decide)).2 (congrArg Prod.snd (sq_succ l h 1)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 1).2,(sq_lt l h 1).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 107)
    (ws := [(sq l h 2).2,(sq l h 2).2]) (v := (sq l h 3).2)
    (f.fin.squares 3 (by decide)).2 (congrArg Prod.snd (sq_succ l h 2)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 2).2,(sq_lt l h 2).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 108)
    (ws := [(sq l h 3).2,(sq l h 3).2]) (v := (sq l h 4).2)
    (f.fin.squares 4 (by decide)).2 (congrArg Prod.snd (sq_succ l h 3)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 3).2,(sq_lt l h 3).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 109)
    (ws := [(sq l h 4).2,(sq l h 4).2]) (v := (sq l h 5).2)
    (f.fin.squares 5 (by decide)).2 (congrArg Prod.snd (sq_succ l h 4)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 4).2,(sq_lt l h 4).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 110)
    (ws := [(sq l h 5).2,(sq l h 5).2]) (v := (sq l h 6).2)
    (f.fin.squares 6 (by decide)).2 (congrArg Prod.snd (sq_succ l h 5)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 5).2,(sq_lt l h 5).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 111)
    (ws := [(sq l h 6).2,(sq l h 6).2]) (v := (sq l h 7).2)
    (f.fin.squares 7 (by decide)).2 (congrArg Prod.snd (sq_succ l h 6)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 6).2,(sq_lt l h 6).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 112)
    (ws := [(sq l h 7).2,(sq l h 7).2]) (v := (sq l h 8).2)
    (f.fin.squares 8 (by decide)).2 (congrArg Prod.snd (sq_succ l h 7)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 7).2,(sq_lt l h 7).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 113)
    (ws := [(sq l h 8).2,(sq l h 8).2]) (v := (sq l h 9).2)
    (f.fin.squares 9 (by decide)).2 (congrArg Prod.snd (sq_succ l h 8)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 8).2,(sq_lt l h 8).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 114)
    (ws := [(sq l h 9).2,(sq l h 9).2]) (v := (sq l h 10).2)
    (f.fin.squares 10 (by decide)).2 (congrArg Prod.snd (sq_succ l h 9)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 9).2,(sq_lt l h 9).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 115)
    (ws := [(sq l h 10).2,(sq l h 10).2]) (v := (sq l h 11).2)
    (f.fin.squares 11 (by decide)).2 (congrArg Prod.snd (sq_succ l h 10)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 10).2,(sq_lt l h 10).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 116)
    (ws := [(sq l h 11).2,(sq l h 11).2]) (v := (sq l h 12).2)
    (f.fin.squares 12 (by decide)).2 (congrArg Prod.snd (sq_succ l h 11)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 11).2,(sq_lt l h 11).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 117)
    (ws := [(sq l h 12).2,(sq l h 12).2]) (v := (sq l h 13).2)
    (f.fin.squares 13 (by decide)).2 (congrArg Prod.snd (sq_succ l h 12)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 12).2,(sq_lt l h 12).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 118)
    (ws := [(sq l h 13).2,(sq l h 13).2]) (v := (sq l h 14).2)
    (f.fin.squares 14 (by decide)).2 (congrArg Prod.snd (sq_succ l h 13)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 13).2,(sq_lt l h 13).2,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 119) (ws := [b,26])
    (v := (AluOp.add 32).apply [b,26]) (K.get rfl) rfl
    ⟨hb.trans (by decide),by decide,trivial⟩ rfl rfl rfl (amount_lt b)
  have r := r.next fun _ hy => step hy hc hw (dst := 120) (ws := [1]) (v := 1)
    (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 121)
    (ws := [1,(AluOp.add 32).apply [b,26]]) (v := factor b) (K.get rfl) rfl
    ⟨by decide,amount_lt b,trivial⟩ rfl rfl rfl (factor_lt b)
  have r := r.next fun _ hy => step hy hc hw (dst := 122) (ws := [factor b])
    (v := cvt 64 (factor b)) (K.get rfl) rfl ⟨factor_lt b,trivial⟩ rfl f.factor rfl
    (cvt_lt _ _)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 123)
    (ws := [(sq l h 14).2,cvt 64 (factor b)]) (v := scaledAt b (sq l h 14).2) f.upper
    rfl (K.get rfl) rfl ⟨(sq_lt l h 14).2,cvt_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 124) (ws := [p]) (v := cvt 32 p)
    (K.get rfl) rfl ⟨hp.trans (by decide),trivial⟩ rfl (cvt_defined cp) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => step hy hc hw (dst := 125)
    (ws := [scaledAt b (sq l h 14).2,cvt 32 p])
    (v := PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p))
    (K.get rfl) rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(125,u (PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p))),
    (122,u (cvt 64 (factor b))),(100,u (horn l h 5).1),(61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- Instructions 132 to 149 compare the scaled lower bound with the next prefix. -/
theorem lower (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1) (hp : p < 2^32)
    (f : Arith l h b) (hs : Abs s 132 (lowerRegs l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 150
      ((143,u (PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p))))::base l h d b p ρ) := by
  have cq : Represents false (cvt 32 (next p)) (next p) :=
    cvt_eq (next_lt p) ((next_lt p).trans (by decide))
  have r : Reach P t R M N s 132 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 126)
    (ws := [(sq l h 0).1,(sq l h 0).1]) (v := (sq l h 1).1)
    (f.fin.squares 1 (by decide)).1 (congrArg Prod.fst (sq_succ l h 0)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 0).1,(sq_lt l h 0).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 127)
    (ws := [(sq l h 1).1,(sq l h 1).1]) (v := (sq l h 2).1)
    (f.fin.squares 2 (by decide)).1 (congrArg Prod.fst (sq_succ l h 1)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 1).1,(sq_lt l h 1).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 128)
    (ws := [(sq l h 2).1,(sq l h 2).1]) (v := (sq l h 3).1)
    (f.fin.squares 3 (by decide)).1 (congrArg Prod.fst (sq_succ l h 2)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 2).1,(sq_lt l h 2).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 129)
    (ws := [(sq l h 3).1,(sq l h 3).1]) (v := (sq l h 4).1)
    (f.fin.squares 4 (by decide)).1 (congrArg Prod.fst (sq_succ l h 3)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 3).1,(sq_lt l h 3).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 130)
    (ws := [(sq l h 4).1,(sq l h 4).1]) (v := (sq l h 5).1)
    (f.fin.squares 5 (by decide)).1 (congrArg Prod.fst (sq_succ l h 4)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 4).1,(sq_lt l h 4).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 131)
    (ws := [(sq l h 5).1,(sq l h 5).1]) (v := (sq l h 6).1)
    (f.fin.squares 6 (by decide)).1 (congrArg Prod.fst (sq_succ l h 5)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 5).1,(sq_lt l h 5).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 132)
    (ws := [(sq l h 6).1,(sq l h 6).1]) (v := (sq l h 7).1)
    (f.fin.squares 7 (by decide)).1 (congrArg Prod.fst (sq_succ l h 6)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 6).1,(sq_lt l h 6).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 133)
    (ws := [(sq l h 7).1,(sq l h 7).1]) (v := (sq l h 8).1)
    (f.fin.squares 8 (by decide)).1 (congrArg Prod.fst (sq_succ l h 7)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 7).1,(sq_lt l h 7).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 134)
    (ws := [(sq l h 8).1,(sq l h 8).1]) (v := (sq l h 9).1)
    (f.fin.squares 9 (by decide)).1 (congrArg Prod.fst (sq_succ l h 8)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 8).1,(sq_lt l h 8).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 135)
    (ws := [(sq l h 9).1,(sq l h 9).1]) (v := (sq l h 10).1)
    (f.fin.squares 10 (by decide)).1 (congrArg Prod.fst (sq_succ l h 9)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 9).1,(sq_lt l h 9).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 136)
    (ws := [(sq l h 10).1,(sq l h 10).1]) (v := (sq l h 11).1)
    (f.fin.squares 11 (by decide)).1 (congrArg Prod.fst (sq_succ l h 10)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 10).1,(sq_lt l h 10).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 137)
    (ws := [(sq l h 11).1,(sq l h 11).1]) (v := (sq l h 12).1)
    (f.fin.squares 12 (by decide)).1 (congrArg Prod.fst (sq_succ l h 11)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 11).1,(sq_lt l h 11).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 138)
    (ws := [(sq l h 12).1,(sq l h 12).1]) (v := (sq l h 13).1)
    (f.fin.squares 13 (by decide)).1 (congrArg Prod.fst (sq_succ l h 12)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 12).1,(sq_lt l h 12).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 139)
    (ws := [(sq l h 13).1,(sq l h 13).1]) (v := (sq l h 14).1)
    (f.fin.squares 14 (by decide)).1 (congrArg Prod.fst (sq_succ l h 13)).symm
    (K.get rfl) rfl ⟨(sq_lt l h 13).1,(sq_lt l h 13).1,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 140) (ws := [p,1]) (v := next p)
    (K.get rfl) rfl ⟨hp.trans (by decide),by decide,trivial⟩ rfl rfl rfl
    ((next_lt p).trans (by decide))
  have r := r.next fun _ hy => step hy hc hw (dst := 141) (ws := [next p])
    (v := cvt 32 (next p)) (K.get rfl) rfl ⟨(next_lt p).trans (by decide),trivial⟩ rfl
    (cvt_defined cq) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 142)
    (ws := [(sq l h 14).1,cvt 64 (factor b)]) (v := scaledAt b (sq l h 14).1) f.lower
    rfl (K.get rfl) rfl ⟨(sq_lt l h 14).1,cvt_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 143)
    (ws := [scaledAt b (sq l h 14).1,cvt 32 (next p)])
    (v := PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p)))
    (K.get rfl) rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(143,u (PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p)))),
    (61,u 0),(56,u l),(57,u h)]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
