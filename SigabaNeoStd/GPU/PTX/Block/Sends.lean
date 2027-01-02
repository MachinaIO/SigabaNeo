import SigabaNeoStd.GPU.PTX.Block.Registers

/-! # A lane's vector store within a shared write by a whole warp

The destination memory records all writers. A single lane promises only
the bytes of its own vector. The code before and after that store is pure.
-/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop}
  {M N : Mem} {s z v y : Thread} {pc : ℕ} {rs : Bindings}

def Sends (P : Machine T) (t : T) (W : Loc → Prop) (M N : Mem) (v z : Thread) :=
  ∀ s, Live s v → ∃ u, Lane P t blank M N s u W ∧ Live u z

theorem Through.receive (h : Through P t R blank M v M z)
    (live : Live s v) (N : Mem) : ∃ u, Lane P t R M N s u blank ∧ Live u z := by
  obtain ⟨u,seg,hu⟩ := h _ live
  exact ⟨u,(seg.toLane (fun _ h => h.elim)).toSpec rfl rfl
    (fun _ _ => rfl) (fun _ h => h.elim),hu⟩

theorem Through.sends (h : Through P t blank blank M v M z) :
    Sends P t blank M N v z := fun _ live => h.receive live N

theorem Through.precede (h : Through P t blank blank M v M y) (g : Sends P t W M N y z) :
    Sends P t W M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h.receive live N
  obtain ⟨u,b,hb⟩ := g _ ha
  exact ⟨u,a.before b,hb⟩

theorem Sends.thenPure (h : Sends P t W M N v y) (g : Through P t blank blank M y M z) :
    Sends P t W M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h _ live
  obtain ⟨u,b,hb⟩ := g.receive ha N
  exact ⟨u,a.after b (fun _ _ x => x.elim),hb⟩

theorem Sends.vector {sp : Win} {w addr : ℕ} {ptr : Src Reg}
    {xs : List (Src Reg)} {vs : List UInt64}
    (inst : (P.env t).code[v.pc]? = some (none,.st .weak sp w ptr xs))
    (ha : v.val (P.env t) ptr = some addr)
    (hv : xs.mapM (v.val (P.env t)) = some (vs.map UInt64.toNat))
    (len : xs.length = vs.length)
    (store : WriteVector (P.env t) N sp w addr vs W)
    (next : v.pc+1 = pc) (regs : holds v.adv rs) :
    Sends P t W M N v (point pc rs) := by
  intro s live
  refine ⟨_,Lane.storeVector live.safe ?_ (live.src ha) (live.args hv) len store,
    live.adv.cut next regs⟩
  rw [live.pc]; exact inst

end PtxSym.Block.Scalar
