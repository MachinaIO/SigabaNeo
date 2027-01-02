import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bridge

/-!
# The store, barrier and load paths for every reduction lane
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

variable {T : Type} {P : Machine T} {t : T} {p : Ports} {C : List PInstr}
    {R : WriteSet} {M N : Mem} {rs : SymRegs} {s : Thread} {i c k : ℕ} {x : ℕ → ℤ}

private theorem head (r : Reg) (x : UInt64) (ρ : SymRegs) :
    look ((r,x)::ρ) r = some x := by rw [look,Nat.beq_refl,Bool.cond_true]

theorem gt_eq (hi : i < 256) (hk : k ≤ 31) :
    gt i k = if k < i then 1 else 0 := by
  unfold gt
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Pure.run {pc n : ℕ} {r : SymRegs}
    (h : Pure C pc n r rs) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hs : Abs s pc r) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) rs :=
  straight hs hc hw n [] rs h.1 (h.2 _ _ _ _)

def share (c i : ℕ) : WriteSet := if i%32 = 0 then slot c (i/32) else blank

def inWarp (x : ℕ → ℤ) (w : ℕ) := Reduction.warp 5 (fun k => x (w*32+k))

theorem Scatter.write (h : Scatter C p rs) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (a : Table (P.env t) c) (snap : Snapshot c x N)
    (hi : i < 256)
    (hs : Abs s p.partialSum.pc (regs p.early p.partialSum i (inWarp x (i/32) (i%32)) rs)) :
    ∃ z, Lane P t blank M N s z (share c i) ∧ Abs z p.bar (pins p i rs) := by
  obtain ⟨y,start,hy⟩ := (h.test i _ hi).run (M := M) (N := N) (R := blank) hc hw hs
  rw [valueTest_eq _ hi] at hy
  unfold share
  by_cases he : i%32 = 0
  · rw [ite_eq_left he]
    let w := i/32
    have hl : w < 8 := by unfold w;omega
    have hp : i = 32*w := by unfold w;omega
    have hr : inWarp x (i/32) (i%32) = Reduction.totals x w := by
      rw [he,Reduction.totals,ite_eq_left hl]
      rfl
    rw [ite_eq_left he,hr,hp] at hy
    obtain ⟨z,fall,hz⟩ := Block.fall (R := blank) (M := M) (N := N) hy hc h.branch (head _ _ _)
    have mem := snap.write a hl
    rw [← putAt_eq hl] at mem
    obtain ⟨u,store,hu⟩ := Block.block (R := blank) (M := M) (N := N) hz hc hw 5 [] [slot c w]
      (pins p (32*w) rs) h.len (fun _ _ e => e.elim) (h.save _ _ _ _ _ _ mem)
    have eq : written [slot c w] = slot c w := by funext l;simp [written,blank]
    rw [eq] at store
    rw [← hp] at hu
    exact ⟨u,start.before (fall.before store),hu⟩
  · rw [ite_eq_right he] at hy ⊢
    obtain ⟨z,skip,hz⟩ := Block.taken (R := blank) (M := M) (N := N) hy hc h.branch
      (v := 1) (head _ _ _) (by decide)
    exact ⟨z,start.before skip,hz.sub (h.skip _ _ _).sub⟩

theorem Gather.other (h : Gather C p rs) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hi : i < 256) (hf : 31 < i)
    (hs : Abs s (p.bar+1) (pins p i rs)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z p.result.pc (regs p p.result i 0 rs) := by
  obtain ⟨y,start,hy⟩ := (h.warp i).run (M := M) (N := N) (R := R) hc hw hs
  rw [gt_eq hi (by decide),ite_eq_left hf] at hy
  obtain ⟨z,skip,hz⟩ := Block.taken (R := R) (M := M) (N := N) hy hc h.done
    (v := 1) (head _ _ _) (by decide)
  exact ⟨z,start.before skip,hz.sub (h.target _ _).sub⟩

theorem Gather.read (h : Gather C p rs) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (a : Table (P.env t) c) (snap : Snapshot c x M) (hi : i < 32)
    (hs : Abs s (p.bar+1) (pins p i rs)) :
    ∃ z, Lane P t (area c) M N s z blank ∧
      Abs z p.reload.pc (regs p p.reload i (Reduction.totals x i) rs) := by
  have hi' : i < 256 := by omega
  obtain ⟨y,start,hy⟩ := (h.warp i).run (M := M) (N := N) (R := area c) hc hw hs
  rw [gt_eq hi' (by decide),ite_eq_right (by omega : ¬31 < i)] at hy
  obtain ⟨a₁,b₁,h₁⟩ := Block.fall (R := area c) (M := M) (N := N) hy hc h.done (head _ _ _)
  obtain ⟨a₂,b₂,h₂⟩ := (h.lane i).run (M := M) (N := N) (R := area c) hc hw h₁
  rw [gt_eq hi' (by decide)] at h₂
  have pre := start.before (b₁.before b₂)
  by_cases he : i < 8
  · rw [ite_eq_right (by omega : ¬7 < i)] at h₂
    obtain ⟨a₃,b₃,h₃⟩ := Block.fall (R := area c) (M := M) (N := N) h₂ hc h.zero (head _ _ _)
    have mem := snap.read a he
    rw [← readAt_eq he] at mem
    obtain ⟨z,fetch,hz⟩ := straight (R := area c) (M := M) (N := N) h₃ hc hw
      4 [u (lo (Reduction.totals x i)),u (Sum.hi (Reduction.totals x i))]
      (regs p p.reload i (Reduction.totals x i) rs) h.len (h.fetch _ _ _ _ _ _ mem)
    rw [h.next] at hz
    exact ⟨z,pre.before (b₃.before fetch),hz⟩
  · rw [ite_eq_left (by omega : 7 < i)] at h₂
    obtain ⟨z,skip,hz⟩ := Block.taken (R := area c) (M := M) (N := N) h₂ hc h.zero
      (v := 1) (head _ _ _) (by decide)
    rw [Reduction.totals,ite_eq_right he]
    exact ⟨z,pre.before skip,hz.sub (h.empty _ _).sub⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
