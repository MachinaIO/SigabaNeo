import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCall

/-!
# Returning all 192 bits to the caller, with arbitrary clobbered carry bits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

open PtxSym.Block.Choice

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

variable {f : Call} {r bucket : ℕ}

private def resultBytes (x : ℕ) : Straight.File ℕ :=
  cells 24 (fun i => 60+i) fun i => bits (Fixed.word x (i/4)) (8*(i%4)) 8

private theorem copy_steps (x : ℕ) : Segment 1390 48 (resultBytes x)
    (cells 6 (fun i => 1343+i) (fun i => join (Fixed.word x i))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem Call.returned_bytes {x : ℕ}
    (code : f.Listing C) (hc : (P.env t).code = C)
    (h : Ready f.site s 1383 (returned (Fixed.word x))) :
    ∃ u, Lane P t R M N s u blank ∧ u.fault = false ∧ u.pc = f.site.entryPc+1390 ∧
      (∀ (i : ℕ), i < 6 → ∀ (j : ℕ), j < 4 → u.regs (f.site.base+60+4*i+j) = some (bits (Fixed.word x i) (8*j) 8)) ∧
      ∀ a < f.site.base, u.regs a = s.regs a := by
  obtain ⟨safe,line,regs⟩ := h
  rw [returned,known_cells] at regs
  have read : ∀ (i : ℕ), i < 6 → ∀ z : Thread,
      (∀ j, j < f.site.base+60 ∨ f.site.base+60+4*6 ≤ j → z.regs j = s.regs j) →
      z.val (P.env t) (.reg (f.site.base+(93+i))) = some (Fixed.word x i) := by
    intro i hi z frame
    rw [TState.val,frame _ (.inr ?_),regs _ hi]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by omega : 60+4*6 ≤ 93+i) _
  obtain ⟨v,path,hv,pc,out,keep⟩ :=
    Unpack.run (R := R) (M := M) (N := N) hc safe line code.leave read
  have jmp : (P.env t).code[v.pc]? = some (none,.bra (f.site.entryPc+1390)) := by
    rw [hc,pc];exact code.jump
  have step : Lane P t R M N v {v with pc := f.site.entryPc+1390} blank :=
    Lane.pure (fun sc => by cases sc <;> simp [reached,jmp]) (ptx_step_bra_taken hv jmp rfl)
  exact ⟨_,path.before step,hv,rfl,out,fun j hj =>
    keep j (.inl (hj.trans_le (Nat.le_add_right _ _)))⟩

theorem Call.run (code : f.Listing C) (hc : (P.env t).code = C)
    (hk : bucket ≤ 31) (h : f.Input s r bucket) :
    Path P t R M N (f.Output s r bucket) s blank := by
  refine f.arguments_run code hc h ?_
  intro z params frame
  obtain ⟨v,core,ret,keep⟩ :=
    execute (R := R) (M := M) (N := N) code.compute hc hk params
  obtain ⟨u,back,su,pc,regs,save⟩ := f.returned_bytes (R := R) (M := M) (N := N) code hc ret
  refine Path.before (core.before back) (code.exit.pass hc code.cc su pc ?_)
  intro y sy loc low high
  let x := Fixed.cutoff r bucket
  have bytes : Known y f.site.base (resultBytes x) := by
    rw [resultBytes,known_cells]
    intro i hi
    rw [high _ (Nat.le_add_right _ _)]
    have a := regs (i/4) (by omega) (i%4) (by omega)
    rw [Nat.add_assoc (f.site.base+60),Nat.div_add_mod,Nat.add_assoc] at a
    exact a
  obtain ⟨w,path,hw,last,out,stable⟩ :=
    Straight.run (R := R) (M := M) (N := N) hc sy loc code.copy (copy_steps x) bytes
  refine Path.plain path ⟨hw,last,?_,?_⟩
  · intro j hj ne
    have hj' := hj.trans_le (Nat.le_add_right _ 36)
    rw [stable _ hj',low _ ne,save _ hj,keep _ hj',frame _ hj ne]
  · rw [known_cells] at out
    intro i hi
    exact (out i hi).trans (congrArg some (join_eq (Fixed.word_lt _ _)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
