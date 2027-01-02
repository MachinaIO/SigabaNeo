import SigabaNeoStd.GPU.PTX.Grid.Admission

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

namespace Spec

variable {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

/-- Synchronization cannot observe a partially written result. Require a
store to every output and status byte, including a status whose value is 0. -/
structure Outputs (S : Spec P n) (sizes : Fin n → ℕ) (status : UInt32)
    (views : Fin n → ByteArray) : Prop where
  status_ok : ∀ k : Fin 4, ∃ t, HasWrite (S.tr t) 5 k.val
    ((status >>> UInt32.ofNat (8 * k.val)) &&& 0xFF).toUInt8
  out_ok : ∀ j : Fin n, ∃ hsz : (views j).size = sizes j,
    ∀ off (hoff : off < sizes j), ∃ t, HasWrite (S.tr t) (6 + j.val) off
      ((views j).data[off]'(by change (views j).data.size = sizes j at hsz; omega))

theorem complete_eq (S : Spec P n) (hc : P.Complete rs) (hr : P.Runs rs)
    (ex : P.Executes rs G) (adm : G.Admitted) (ord : Grounded G) : rs = S.tr := by
  have hi := issued_of_runs hr
  have hp := S.prefixes hi ex adm ord
  funext t
  obtain ⟨s, hrun, hterm⟩ := hc t
  obtain ⟨hpre, hs_eq⟩ := S.replay_prefix hi ex adm ord (run_later hrun) (List.prefix_refl _)
  rcases hpre.length_le.eq_or_lt with h | h
  · exact hpre.eq_of_length h
  · exfalso
    rcases hterm with hx | ⟨u, i, r, j, hown, _⟩
    · have hv : Valid (P.env t) (S.st t (rs t).length) _ _ := (S.path t).seg.step_valid _ h
      rw [← hs_eq] at hv
      simp only [Valid, Exited] at hv hx
      rw [hx] at hv; exact hv
    · simp [ownAt, Option.bind_eq_some_iff] at hown
      obtain ⟨rec, hrec, blk, hblk, ho⟩ := hown
      have htr : (S.tr u)[i]? = some rec :=
        (agree hp (List.getElem?_eq_some_iff.mp hrec).1).symm.trans hrec
      rcases S.recs u i rec htr with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        simp [recPure, recExit, recRead, recWrite] at hblk
      · subst hblk; cases j <;> simp at ho
      · subst hblk; cases j <;> simp at ho
      · subst hblk; cases j <;> simp at ho

theorem last_byte (S : Spec P n) (ex : P.Executes S.tr G) (adm : G.Admitted)
    {k off : ℕ} {b : UInt8} (h : ∃ t, HasWrite (S.tr t) k off b) : LastHeapByte G k off b := by
  obtain ⟨t, i, ls, v, idx, htr, hidx, hb⟩ := h
  obtain ⟨w, hw⟩ := event_at ex htr
  have hl := List.mem_of_getElem? hidx
  have hww : G.Writes w := by simp [Writes, acc?, hw, Op.mapR, Op.writes]
  have hn : ¬ G.IsInit w := by rintro ⟨_, _, he⟩; rw [hw] at he; cases he
  have hwi : G.In w (.heap k off) := by simpa [In, fp, hw, Ev.fp] using hl
  refine ⟨w, idx, hww, by simpa [fp, hw, Ev.fp] using hidx, ?_,
    by simpa [wv, acc?, hw, Op.mapR] using hb⟩
  intro w' hwr' hIn' hco
  by_cases hi : G.IsInit w'
  · have hback := adm.wf.co_init w' w hi hww ⟨_, hIn', hwi⟩ (by rintro rfl; contradiction)
    exact adm.wf.co_irrefl w (adm.wf.co_trans w w' w hco hback ⟨_, hwi, hwi⟩)
  · obtain rfl := S.unique_write ex (fun _ => List.prefix_refl _) hww hn hwr' hi hwi hIn'
    exact adm.wf.co_irrefl w hco

theorem executes [Finite T] (S : Spec P n) {sizes : Fin n → ℕ} {status : UInt32}
    {views : Fin n → ByteArray} (h : S.Outputs sizes status views) :
    Executes P sizes status views := by
  refine ⟨S.safe, ⟨S.tr, S.complete_runs.1, S.complete_runs.2, S.WitnessEv, S.witness,
    S.witness_exec, S.witness_admitted, S.witness_grounded⟩, ?_⟩
  intro rs hc hr E G ex adm ord
  obtain rfl := S.complete_eq hc hr ex adm ord
  refine ⟨(S.no_faults ex adm (fun _ => List.prefix_refl _)).2.2,
    fun k => S.last_byte ex adm (h.status_ok k), fun j => ?_⟩
  obtain ⟨hsz, hout⟩ := h.out_ok j
  exact ⟨hsz, fun off hoff => S.last_byte ex adm (hout off hoff)⟩

end Spec

end PtxSym.Grid
