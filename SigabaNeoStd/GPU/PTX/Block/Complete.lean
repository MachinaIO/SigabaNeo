import SigabaNeoStd.GPU.PTX.Block.Saved

/-! # Keeping the caller's registers while reading some of them -/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {s v z : Thread} {R W : Loc → Prop}
  {b pc : ℕ} {rs : Bindings} {M N : Mem} {C : List PInstr}

def complete (s v : Thread) : Thread :=
  {v with regs := fun i => match v.regs i with | some x => some x | none => s.regs i}

theorem Live.complete (h : Live s v) : Live s (Scalar.complete s v) := by
  refine ⟨h.pc,h.safe,?_⟩
  intro i x p
  simp only [Scalar.complete] at p
  split at p
  · rename_i y hy
    exact (h.reg _ _ hy).trans p
  · exact p

theorem protectedPath {path : TransferPath} (code : (P.env t).code = C)
    (out : ∀ l, path.writes l ↔ W l)
    (work : ∀ s, Kept.path b (P.env t) C M N (fun y => y.pc = pc ∧ holds y rs) path R
      (complete s v)) :
    Preserves P t b R W M N v (point pc rs) := by
  obtain rfl := funext fun l => propext (out l)
  intro s live
  have kept : Kept b s (complete s v) := by
    intro i _ x hx
    simp only [complete]
    split
    · rename_i y hy
      exact (live.reg _ _ hy).symm.trans hx
    · exact hx
  obtain ⟨a,_,go,h,⟨eq,r⟩,low⟩ := TransferPath.sound live.complete code (kept.protect (work s))
  exact ⟨a,go,h.cut eq r,fun i hi x hx => h.reg _ _ (low i hi x hx)⟩

theorem Kept.smaller (h : Kept b s z) {k : ℕ} (hk : k ≤ b) : Kept k s z :=
  fun r hr => h r (hr.trans_le hk)

theorem Preserves.smaller (h : Preserves P t b R W M N s z) {k : ℕ} (hk : k ≤ b) :
    Preserves P t k R W M N s z := by
  intro x hx
  obtain ⟨u,g,f,keep⟩ := h x hx
  exact ⟨u,g,f,keep.smaller hk⟩

end PtxSym.Block.Scalar
