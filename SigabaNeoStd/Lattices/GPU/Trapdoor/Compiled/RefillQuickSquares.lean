import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillQuickTaylor

/-!
# Instructions 1075 to 1112 of decision_refill_kernel

Fourteen directed squarings of each Taylor word, the scaling by `2^26` and
the two comparisons with the coin prefix. The kernel extracts the prefix a
second time from the first coin word before the lower comparison.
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

/-- Registers while the lower word is squared. -/
def lowerRegs (σ : Shape) (l h c : ℕ) (ρ : SymRegs) : SymRegs := (σ.reg 885,u (horn l h 5).1)::base
    σ l h c ρ

/-- The shift of instructions 1025 and 1093 keeps the leading 26 bits of a coin word. -/
theorem shift_eq (hc : c < 2^64) : (AluOp.shr 64 false).apply [c,38] = c / 2^38 := by
  simp [AluOp.apply,Nat.shiftRight_eq_div_pow]
  omega

/-- The truncation of instructions 1026 and 1094 keeps the prefix. -/
theorem keep_eq (hc : c < 2^64) : (AluOp.cvt 32 64 false).apply [c / 2^38] = c / 2^38 := by
  simp [AluOp.apply]
  omega

theorem prefix_lt (hc : c < 2^64) : c / 2^38 < 2^32 := by omega

/-- Instructions 1075 to 1091 compare the scaled upper bound with the prefix. -/
theorem upper (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (hp : c < 2^64) (f : Finite l h) (hs : Abs s (σ.pc 1075) (powers σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1092)
      ((σ.reg 906,u (PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38))))::lowerRegs σ l h c ρ) := by
  shapes σ <;>
  · have pl := prefix_lt hp
    have cp : Represents false (cvt 32 (c / 2^38)) (c / 2^38 : ℕ) :=
      cvt_eq pl (pl.trans (by decide))
    have r : Reach P t R M N s (σ.pc 1075) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 890)
      (ws := [(sq l h 0).2,(sq l h 0).2]) (v := (sq l h 1).2) (f.squares 1 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 0)).symm rfl rfl
      ⟨(sq_lt l h 0).2,(sq_lt l h 0).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 891)
      (ws := [(sq l h 1).2,(sq l h 1).2]) (v := (sq l h 2).2) (f.squares 2 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 1)).symm rfl rfl
      ⟨(sq_lt l h 1).2,(sq_lt l h 1).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 892)
      (ws := [(sq l h 2).2,(sq l h 2).2]) (v := (sq l h 3).2) (f.squares 3 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 2)).symm rfl rfl
      ⟨(sq_lt l h 2).2,(sq_lt l h 2).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 893)
      (ws := [(sq l h 3).2,(sq l h 3).2]) (v := (sq l h 4).2) (f.squares 4 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 3)).symm rfl rfl
      ⟨(sq_lt l h 3).2,(sq_lt l h 3).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 894)
      (ws := [(sq l h 4).2,(sq l h 4).2]) (v := (sq l h 5).2) (f.squares 5 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 4)).symm rfl rfl
      ⟨(sq_lt l h 4).2,(sq_lt l h 4).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 895)
      (ws := [(sq l h 5).2,(sq l h 5).2]) (v := (sq l h 6).2) (f.squares 6 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 5)).symm rfl rfl
      ⟨(sq_lt l h 5).2,(sq_lt l h 5).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 896)
      (ws := [(sq l h 6).2,(sq l h 6).2]) (v := (sq l h 7).2) (f.squares 7 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 6)).symm rfl rfl
      ⟨(sq_lt l h 6).2,(sq_lt l h 6).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 897)
      (ws := [(sq l h 7).2,(sq l h 7).2]) (v := (sq l h 8).2) (f.squares 8 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 7)).symm rfl rfl
      ⟨(sq_lt l h 7).2,(sq_lt l h 7).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 898)
      (ws := [(sq l h 8).2,(sq l h 8).2]) (v := (sq l h 9).2) (f.squares 9 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 8)).symm rfl rfl
      ⟨(sq_lt l h 8).2,(sq_lt l h 8).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 899)
      (ws := [(sq l h 9).2,(sq l h 9).2]) (v := (sq l h 10).2) (f.squares 10 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 9)).symm rfl rfl
      ⟨(sq_lt l h 9).2,(sq_lt l h 9).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 900)
      (ws := [(sq l h 10).2,(sq l h 10).2]) (v := (sq l h 11).2) (f.squares 11 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 10)).symm rfl rfl
      ⟨(sq_lt l h 10).2,(sq_lt l h 10).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 901)
      (ws := [(sq l h 11).2,(sq l h 11).2]) (v := (sq l h 12).2) (f.squares 12 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 11)).symm rfl rfl
      ⟨(sq_lt l h 11).2,(sq_lt l h 11).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 902)
      (ws := [(sq l h 12).2,(sq l h 12).2]) (v := (sq l h 13).2) (f.squares 13 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 12)).symm rfl rfl
      ⟨(sq_lt l h 12).2,(sq_lt l h 12).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := σ.reg 903)
      (ws := [(sq l h 13).2,(sq l h 13).2]) (v := (sq l h 14).2) (f.squares 14 (by decide)).2
      (congrArg Prod.snd (sq_succ l h 13)).symm rfl rfl
      ⟨(sq_lt l h 13).2,(sq_lt l h 13).2,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := σ.reg 904)
      (ws := [(sq l h 14).2,4724276009111650304]) (v := scaled (sq l h 14).2) f.upper
      rfl rfl rfl ⟨(sq_lt l h 14).2,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 905) (ws := [c / 2^38])
      (v := cvt 32 (c / 2^38))
      rfl rfl ⟨pl.trans (by decide),trivial⟩ rfl (cvt_defined cp) rfl (cvt_lt _ _)
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 906)
      (ws := [scaled (sq l h 14).2,cvt 32 (c / 2^38)])
      (v := PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38)))
      rfl rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 906,u (PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38)))),
      (σ.reg 885,u (horn l h 5).1),(σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u
          (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- Instructions 1093 to 1112 compare the scaled lower bound with the next prefix. The
split shape keeps the prefix of instruction 1026 and omits instructions 1093 and 1094. -/
theorem lower (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (hp : c < 2^64) (f : Finite l h) (hs : Abs s (σ.pc 1093) (lowerRegs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1113)
      ((σ.reg 926,u (PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38)))))::base σ l h c ρ) :=
          by
  shapes σ
  · have pl := prefix_lt hp
    have cq : Represents false (cvt 32 (next (c / 2^38))) (next (c / 2^38)) :=
      cvt_eq (next_lt _) ((next_lt _).trans (by decide))
    have r : Reach P t R M N s (σ.pc 1093) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 907) (ws := [c,38]) (v := c / 2^38)
      rfl rfl ⟨hp,by decide,trivial⟩ rfl rfl (shift_eq hp) (pl.trans (by decide))
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 908) (ws := [c / 2^38]) (v := c / 2^38)
      rfl rfl ⟨pl.trans (by decide),trivial⟩ rfl rfl (keep_eq hp) (pl.trans (by decide))
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 909)
      (ws := [(sq l h 0).1,(sq l h 0).1]) (v := (sq l h 1).1) (f.squares 1 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 0)).symm rfl rfl
      ⟨(sq_lt l h 0).1,(sq_lt l h 0).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 910)
      (ws := [(sq l h 1).1,(sq l h 1).1]) (v := (sq l h 2).1) (f.squares 2 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 1)).symm rfl rfl
      ⟨(sq_lt l h 1).1,(sq_lt l h 1).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 911)
      (ws := [(sq l h 2).1,(sq l h 2).1]) (v := (sq l h 3).1) (f.squares 3 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 2)).symm rfl rfl
      ⟨(sq_lt l h 2).1,(sq_lt l h 2).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 912)
      (ws := [(sq l h 3).1,(sq l h 3).1]) (v := (sq l h 4).1) (f.squares 4 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 3)).symm rfl rfl
      ⟨(sq_lt l h 3).1,(sq_lt l h 3).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 913)
      (ws := [(sq l h 4).1,(sq l h 4).1]) (v := (sq l h 5).1) (f.squares 5 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 4)).symm rfl rfl
      ⟨(sq_lt l h 4).1,(sq_lt l h 4).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 914)
      (ws := [(sq l h 5).1,(sq l h 5).1]) (v := (sq l h 6).1) (f.squares 6 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 5)).symm rfl rfl
      ⟨(sq_lt l h 5).1,(sq_lt l h 5).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 915)
      (ws := [(sq l h 6).1,(sq l h 6).1]) (v := (sq l h 7).1) (f.squares 7 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 6)).symm rfl rfl
      ⟨(sq_lt l h 6).1,(sq_lt l h 6).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 916)
      (ws := [(sq l h 7).1,(sq l h 7).1]) (v := (sq l h 8).1) (f.squares 8 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 7)).symm rfl rfl
      ⟨(sq_lt l h 7).1,(sq_lt l h 7).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 917)
      (ws := [(sq l h 8).1,(sq l h 8).1]) (v := (sq l h 9).1) (f.squares 9 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 8)).symm rfl rfl
      ⟨(sq_lt l h 8).1,(sq_lt l h 8).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 918)
      (ws := [(sq l h 9).1,(sq l h 9).1]) (v := (sq l h 10).1) (f.squares 10 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 9)).symm rfl rfl
      ⟨(sq_lt l h 9).1,(sq_lt l h 9).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 919)
      (ws := [(sq l h 10).1,(sq l h 10).1]) (v := (sq l h 11).1) (f.squares 11 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 10)).symm rfl rfl
      ⟨(sq_lt l h 10).1,(sq_lt l h 10).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 920)
      (ws := [(sq l h 11).1,(sq l h 11).1]) (v := (sq l h 12).1) (f.squares 12 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 11)).symm rfl rfl
      ⟨(sq_lt l h 11).1,(sq_lt l h 11).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 921)
      (ws := [(sq l h 12).1,(sq l h 12).1]) (v := (sq l h 13).1) (f.squares 13 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 12)).symm rfl rfl
      ⟨(sq_lt l h 12).1,(sq_lt l h 12).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 922)
      (ws := [(sq l h 13).1,(sq l h 13).1]) (v := (sq l h 14).1) (f.squares 14 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 13)).symm rfl rfl
      ⟨(sq_lt l h 13).1,(sq_lt l h 13).1,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 923) (ws := [c / 2^38,1])
      (v := next (c / 2^38))
      rfl rfl ⟨pl.trans (by decide),by decide,trivial⟩ rfl rfl rfl
      ((next_lt _).trans (by decide))
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 924) (ws := [next (c / 2^38)])
      (v := cvt 32 (next (c / 2^38)))
      rfl rfl ⟨(next_lt _).trans (by decide),trivial⟩ rfl (cvt_defined cq) rfl (cvt_lt _ _)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := σ.reg 925)
      (ws := [(sq l h 14).1,4724276009111650304]) (v := scaled (sq l h 14).1) f.lower
      rfl rfl rfl ⟨(sq_lt l h 14).1,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 926)
      (ws := [scaled (sq l h 14).1,cvt 32 (next (c / 2^38))])
      (v := PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))))
      rfl rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 926,u (PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))))),
      (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩
  · have pl := prefix_lt hp
    have cq : Represents false (cvt 32 (next (c / 2^38))) (next (c / 2^38)) :=
      cvt_eq (next_lt _) ((next_lt _).trans (by decide))
    have r : Reach P t R M N s (σ.pc 1093) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 909)
      (ws := [(sq l h 0).1,(sq l h 0).1]) (v := (sq l h 1).1) (f.squares 1 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 0)).symm rfl rfl
      ⟨(sq_lt l h 0).1,(sq_lt l h 0).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 910)
      (ws := [(sq l h 1).1,(sq l h 1).1]) (v := (sq l h 2).1) (f.squares 2 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 1)).symm rfl rfl
      ⟨(sq_lt l h 1).1,(sq_lt l h 1).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 911)
      (ws := [(sq l h 2).1,(sq l h 2).1]) (v := (sq l h 3).1) (f.squares 3 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 2)).symm rfl rfl
      ⟨(sq_lt l h 2).1,(sq_lt l h 2).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 912)
      (ws := [(sq l h 3).1,(sq l h 3).1]) (v := (sq l h 4).1) (f.squares 4 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 3)).symm rfl rfl
      ⟨(sq_lt l h 3).1,(sq_lt l h 3).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 913)
      (ws := [(sq l h 4).1,(sq l h 4).1]) (v := (sq l h 5).1) (f.squares 5 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 4)).symm rfl rfl
      ⟨(sq_lt l h 4).1,(sq_lt l h 4).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 914)
      (ws := [(sq l h 5).1,(sq l h 5).1]) (v := (sq l h 6).1) (f.squares 6 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 5)).symm rfl rfl
      ⟨(sq_lt l h 5).1,(sq_lt l h 5).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 915)
      (ws := [(sq l h 6).1,(sq l h 6).1]) (v := (sq l h 7).1) (f.squares 7 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 6)).symm rfl rfl
      ⟨(sq_lt l h 6).1,(sq_lt l h 6).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 916)
      (ws := [(sq l h 7).1,(sq l h 7).1]) (v := (sq l h 8).1) (f.squares 8 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 7)).symm rfl rfl
      ⟨(sq_lt l h 7).1,(sq_lt l h 7).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 917)
      (ws := [(sq l h 8).1,(sq l h 8).1]) (v := (sq l h 9).1) (f.squares 9 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 8)).symm rfl rfl
      ⟨(sq_lt l h 8).1,(sq_lt l h 8).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 918)
      (ws := [(sq l h 9).1,(sq l h 9).1]) (v := (sq l h 10).1) (f.squares 10 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 9)).symm rfl rfl
      ⟨(sq_lt l h 9).1,(sq_lt l h 9).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 919)
      (ws := [(sq l h 10).1,(sq l h 10).1]) (v := (sq l h 11).1) (f.squares 11 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 10)).symm rfl rfl
      ⟨(sq_lt l h 10).1,(sq_lt l h 10).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 920)
      (ws := [(sq l h 11).1,(sq l h 11).1]) (v := (sq l h 12).1) (f.squares 12 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 11)).symm rfl rfl
      ⟨(sq_lt l h 11).1,(sq_lt l h 11).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 921)
      (ws := [(sq l h 12).1,(sq l h 12).1]) (v := (sq l h 13).1) (f.squares 13 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 12)).symm rfl rfl
      ⟨(sq_lt l h 12).1,(sq_lt l h 12).1,trivial⟩ rfl
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := σ.reg 922)
      (ws := [(sq l h 13).1,(sq l h 13).1]) (v := (sq l h 14).1) (f.squares 14 (by decide)).1
      (congrArg Prod.fst (sq_succ l h 13)).symm rfl rfl
      ⟨(sq_lt l h 13).1,(sq_lt l h 13).1,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 923) (ws := [c / 2^38,1])
      (v := next (c / 2^38))
      rfl rfl ⟨pl.trans (by decide),by decide,trivial⟩ rfl rfl rfl
      ((next_lt _).trans (by decide))
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 924) (ws := [next (c / 2^38)])
      (v := cvt 32 (next (c / 2^38)))
      rfl rfl ⟨(next_lt _).trans (by decide),trivial⟩ rfl (cvt_defined cq) rfl (cvt_lt _ _)
    have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := σ.reg 925)
      (ws := [(sq l h 14).1,4724276009111650304]) (v := scaled (sq l h 14).1) f.lower
      rfl rfl rfl ⟨(sq_lt l h 14).1,by decide,trivial⟩ rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 926)
      (ws := [scaled (sq l h 14).1,cvt 32 (next (c / 2^38))])
      (v := PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))))
      rfl rfl ⟨alu_lt _ _ _,cvt_lt _ _,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 926,u (PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))))),
      (σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
