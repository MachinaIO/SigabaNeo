import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPTaylor

/-!
# Instructions 924 to 959 of decision_first_kernel

Fourteen directed squarings of each Taylor word, the scaling by `2^26` and
the two comparisons with the coin prefix.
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

/-- Registers while the lower word is squared. -/
def lowerRegs (l h p : ℕ) (ρ : SymRegs) : SymRegs := (808,u (horn l h 5).1)::base l h p ρ

theorem next_lt (p : ℕ) : next p < 2^32 := Nat.mod_lt _ (by decide)

/-- Instructions 924 to 940 compare the scaled upper bound with the prefix. -/
theorem upper (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hρ : ∀ a ∈ ρ, a.1 < 758)
    (hp : p < 2^32) (f : Finite l h) (hs : Abs s 924 (powers l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 941
      ((829,u (PTX.le (scaled (sq l h 14).2) (cvt 32 p)))::lowerRegs l h p ρ) := by
  have cp : Represents false (cvt 32 p) p := cvt_eq hp (hp.trans (by decide))
  have r : Reach P t R M N s 924 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 813)
    (ws := [(sq l h 0).2,(sq l h 0).2]) (v := (sq l h 1).2) (f.squares 1 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 0)).symm rfl rfl
    ⟨(sq_lt l h 0).2,(sq_lt l h 0).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 814)
    (ws := [(sq l h 1).2,(sq l h 1).2]) (v := (sq l h 2).2) (f.squares 2 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 1)).symm rfl rfl
    ⟨(sq_lt l h 1).2,(sq_lt l h 1).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 815)
    (ws := [(sq l h 2).2,(sq l h 2).2]) (v := (sq l h 3).2) (f.squares 3 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 2)).symm rfl rfl
    ⟨(sq_lt l h 2).2,(sq_lt l h 2).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 816)
    (ws := [(sq l h 3).2,(sq l h 3).2]) (v := (sq l h 4).2) (f.squares 4 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 3)).symm rfl rfl
    ⟨(sq_lt l h 3).2,(sq_lt l h 3).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 817)
    (ws := [(sq l h 4).2,(sq l h 4).2]) (v := (sq l h 5).2) (f.squares 5 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 4)).symm rfl rfl
    ⟨(sq_lt l h 4).2,(sq_lt l h 4).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 818)
    (ws := [(sq l h 5).2,(sq l h 5).2]) (v := (sq l h 6).2) (f.squares 6 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 5)).symm rfl rfl
    ⟨(sq_lt l h 5).2,(sq_lt l h 5).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 819)
    (ws := [(sq l h 6).2,(sq l h 6).2]) (v := (sq l h 7).2) (f.squares 7 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 6)).symm rfl rfl
    ⟨(sq_lt l h 6).2,(sq_lt l h 6).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 820)
    (ws := [(sq l h 7).2,(sq l h 7).2]) (v := (sq l h 8).2) (f.squares 8 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 7)).symm rfl rfl
    ⟨(sq_lt l h 7).2,(sq_lt l h 7).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 821)
    (ws := [(sq l h 8).2,(sq l h 8).2]) (v := (sq l h 9).2) (f.squares 9 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 8)).symm rfl rfl
    ⟨(sq_lt l h 8).2,(sq_lt l h 8).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 822)
    (ws := [(sq l h 9).2,(sq l h 9).2]) (v := (sq l h 10).2) (f.squares 10 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 9)).symm rfl rfl
    ⟨(sq_lt l h 9).2,(sq_lt l h 9).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 823)
    (ws := [(sq l h 10).2,(sq l h 10).2]) (v := (sq l h 11).2) (f.squares 11 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 10)).symm rfl rfl
    ⟨(sq_lt l h 10).2,(sq_lt l h 10).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 824)
    (ws := [(sq l h 11).2,(sq l h 11).2]) (v := (sq l h 12).2) (f.squares 12 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 11)).symm rfl rfl
    ⟨(sq_lt l h 11).2,(sq_lt l h 11).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 825)
    (ws := [(sq l h 12).2,(sq l h 12).2]) (v := (sq l h 13).2) (f.squares 13 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 12)).symm rfl rfl
    ⟨(sq_lt l h 12).2,(sq_lt l h 12).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 826)
    (ws := [(sq l h 13).2,(sq l h 13).2]) (v := (sq l h 14).2) (f.squares 14 (by decide)).2
    (congrArg Prod.snd (sq_succ l h 13)).symm rfl rfl
    ⟨(sq_lt l h 13).2,(sq_lt l h 13).2,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 827)
    (ws := [(sq l h 14).2,4724276009111650304]) (v := scaled (sq l h 14).2) f.upper
    rfl rfl rfl ⟨(sq_lt l h 14).2,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 828) (ws := [p]) (v := cvt 32 p)
    rfl rfl ⟨hp.trans (by decide),trivial⟩ rfl (cvt_defined cp) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => step hy hc hw (dst := 829)
    (ws := [scaled (sq l h 14).2,cvt 32 p]) (v := PTX.le (scaled (sq l h 14).2) (cvt 32 p))
    rfl rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(829,u (PTX.le (scaled (sq l h 14).2) (cvt 32 p))),
    (808,u (horn l h 5).1),(769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- Instructions 942 to 959 compare the scaled lower bound with the next prefix. -/
theorem lower (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hρ : ∀ a ∈ ρ, a.1 < 758)
    (hp : p < 2^32) (f : Finite l h) (hs : Abs s 942 (lowerRegs l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 960
      ((847,u (PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p))))::base l h p ρ) := by
  have cq : Represents false (cvt 32 (next p)) (next p) :=
    cvt_eq (next_lt p) ((next_lt p).trans (by decide))
  have r : Reach P t R M N s 942 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 830)
    (ws := [(sq l h 0).1,(sq l h 0).1]) (v := (sq l h 1).1) (f.squares 1 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 0)).symm rfl rfl
    ⟨(sq_lt l h 0).1,(sq_lt l h 0).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 831)
    (ws := [(sq l h 1).1,(sq l h 1).1]) (v := (sq l h 2).1) (f.squares 2 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 1)).symm rfl rfl
    ⟨(sq_lt l h 1).1,(sq_lt l h 1).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 832)
    (ws := [(sq l h 2).1,(sq l h 2).1]) (v := (sq l h 3).1) (f.squares 3 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 2)).symm rfl rfl
    ⟨(sq_lt l h 2).1,(sq_lt l h 2).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 833)
    (ws := [(sq l h 3).1,(sq l h 3).1]) (v := (sq l h 4).1) (f.squares 4 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 3)).symm rfl rfl
    ⟨(sq_lt l h 3).1,(sq_lt l h 3).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 834)
    (ws := [(sq l h 4).1,(sq l h 4).1]) (v := (sq l h 5).1) (f.squares 5 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 4)).symm rfl rfl
    ⟨(sq_lt l h 4).1,(sq_lt l h 4).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 835)
    (ws := [(sq l h 5).1,(sq l h 5).1]) (v := (sq l h 6).1) (f.squares 6 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 5)).symm rfl rfl
    ⟨(sq_lt l h 5).1,(sq_lt l h 5).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 836)
    (ws := [(sq l h 6).1,(sq l h 6).1]) (v := (sq l h 7).1) (f.squares 7 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 6)).symm rfl rfl
    ⟨(sq_lt l h 6).1,(sq_lt l h 6).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 837)
    (ws := [(sq l h 7).1,(sq l h 7).1]) (v := (sq l h 8).1) (f.squares 8 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 7)).symm rfl rfl
    ⟨(sq_lt l h 7).1,(sq_lt l h 7).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 838)
    (ws := [(sq l h 8).1,(sq l h 8).1]) (v := (sq l h 9).1) (f.squares 9 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 8)).symm rfl rfl
    ⟨(sq_lt l h 8).1,(sq_lt l h 8).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 839)
    (ws := [(sq l h 9).1,(sq l h 9).1]) (v := (sq l h 10).1) (f.squares 10 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 9)).symm rfl rfl
    ⟨(sq_lt l h 9).1,(sq_lt l h 9).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 840)
    (ws := [(sq l h 10).1,(sq l h 10).1]) (v := (sq l h 11).1) (f.squares 11 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 10)).symm rfl rfl
    ⟨(sq_lt l h 10).1,(sq_lt l h 10).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 841)
    (ws := [(sq l h 11).1,(sq l h 11).1]) (v := (sq l h 12).1) (f.squares 12 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 11)).symm rfl rfl
    ⟨(sq_lt l h 11).1,(sq_lt l h 11).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 842)
    (ws := [(sq l h 12).1,(sq l h 12).1]) (v := (sq l h 13).1) (f.squares 13 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 12)).symm rfl rfl
    ⟨(sq_lt l h 12).1,(sq_lt l h 12).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 843)
    (ws := [(sq l h 13).1,(sq l h 13).1]) (v := (sq l h 14).1) (f.squares 14 (by decide)).1
    (congrArg Prod.fst (sq_succ l h 13)).symm rfl rfl
    ⟨(sq_lt l h 13).1,(sq_lt l h 13).1,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 844) (ws := [p,1]) (v := next p)
    rfl rfl ⟨hp.trans (by decide),by decide,trivial⟩ rfl rfl rfl ((next_lt p).trans (by decide))
  have r := r.next fun _ hy => step hy hc hw (dst := 845) (ws := [next p]) (v := cvt 32 (next p))
    rfl rfl ⟨(next_lt p).trans (by decide),trivial⟩ rfl (cvt_defined cq) rfl (cvt_lt _ _)
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 846)
    (ws := [(sq l h 14).1,4724276009111650304]) (v := scaled (sq l h 14).1) f.lower
    rfl rfl rfl ⟨(sq_lt l h 14).1,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 847)
    (ws := [scaled (sq l h 14).1,cvt 32 (next p)])
    (v := PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p)))
    rfl rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(847,u (PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p)))),
    (769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
