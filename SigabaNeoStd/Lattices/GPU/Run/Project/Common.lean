import SigabaNeoStd.Lattices.GPU.Run.Project.Join
import SigabaNeoStd.Lattices.GPU.Run.Project.Depot

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

variable {d : KDecoded}

/-! Loop branches and extension of the signed byte flag are shared
by both instantiations of the CRT conversion kernel. -/

variable {R : Loc → Prop} {pc dst r : ℕ} {ρ : SymRegs} {C : List PInstr}

theorem eq_zero {n : ℕ} (hn : 0 < n) (hb : n < 2^64) :
    (if u n = 0 then (1:UInt64) else 0) = 0 := by
  apply ite_eq_right
  intro e
  have h := congrArg UInt64.toNat e
  rw [toNat_ofNat_lt hb,UInt64.toNat_zero] at h
  omega

theorem test_next {i n : ℕ} (hi : i < n) (hn : n < 2^64) :
    (if (u i + 1).toNat < (u n).toNat then (1:UInt64) else 0) =
      (if i+1 < n then 1 else 0) := by
  rw [show (1:UInt64) = u 1 from rfl,← UInt64.ofNat_add,
    toNat_ofNat_lt (by omega),toNat_ofNat_lt hn]

theorem increment (j : ℕ) : u j + 1 = u (j+1) := (UInt64.ofNat_add _ _).symm

theorem repeatIf (condition : Prop) [Decidable condition]
    (h : Abs s pc ((r,if condition then 1 else 0)::ρ))
    (hc : (P.env t).code = C) (hi : C[pc]? = some (some (r,true),.bra dst))
    (liveOut : Live ((r,if condition then 1 else 0)::ρ) ρ) :
    ∃ a, Lane P t R M N s a blank ∧ Abs a (if condition then dst else pc+1) ρ := by
  by_cases b : condition
  · rw [ite_eq_left b]
    obtain ⟨a,run,ha⟩ := taken (R := R) (M := M) (N := N) h hc hi
      (v := 1) (by simp [look,b]) (by decide)
    exact ⟨a,run,ha.sub liveOut.sub⟩
  · rw [ite_eq_right b]
    obtain ⟨a,run,ha⟩ := fall (R := R) (M := M) (N := N) h hc hi (by simp [look,b])
    exact ⟨a,run,ha.sub liveOut.sub⟩

theorem extend_flag (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.cvt 16 8 true) r [.reg r])) (hr : look ρ r = some 0) :
    ∃ a, Lane P t R M N s a blank ∧ Abs a (pc+1) ((r,0)::ρ) := by
  have act : (P.env t).code[s.pc]? = some (none,.alu (.cvt 16 8 true) r [.reg r]) := by
    rw [hc,h.2.1];exact hi
  have hv : ([.reg r] : List (Src Reg)).mapM (s.val (P.env t)) = some [0] := by
    simp [TState.val,h.2.2 _ _ hr]
  have step := ptx_step_alu h.1 act rfl hv rfl
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,act]) step,h.set r 0⟩

theorem written_one (W : Loc → Prop) : written [W] = W := by
  funext l;simp [written,blank]

def fields (w : ℕ) (p : Param) (L : Layout) (b : Bool) (j : ℕ) :=
  [u (w*p.matrix.cols*p.degree),u (p.base w L b j),u (w*p.degree),u w,u w]

theorem src_free (w : ℕ) (t : Id p) (j : ℕ) (l : Loc) :
    privateWord w t false j l → ¬ Block.ro 1 l := by
  rintro ⟨_,_,rfl⟩ h
  exact h

theorem dst_free (w : ℕ) (t : Id p) (j : ℕ) (l : Loc) :
    cellBytes w t j l → ¬lastReads w t l := by
  rintro ⟨_,_,rfl⟩ (h|⟨_,_,_,_,h⟩)
  · exact Bool.noConfusion h
  · cases h

end SigabaNeo.Lattices.GPU.Project
