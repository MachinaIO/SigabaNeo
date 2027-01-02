import SigabaNeoStd.GPU.PTX.Grid.Witness

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

namespace Spec

set_option maxHeartbeats 1200000 in
/-- The initial-memory execution is admitted by the original weak-memory
model, including coherence, waits, No Thin Air and the atomicity axioms. -/
theorem witness_admitted (S : Spec P n) : S.witness.Admitted := by
  let W := S.witness
  have hex := S.witness_exec
  have hwf : W.WF := S.witness_wf
  have hkind : ∀ a, Kind S W a := S.kind hex (fun _ => List.prefix_refl _)
  have hno_issue : ∀ e, W.issueOf e = none := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [issueOf, h]
  have hno_blocks : ∀ e, W.blocks e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [blocks, acc?, h, Op.mapR, Op.blocks]
  have hno_obj : ∀ e, W.obj e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [obj, acc?, h, Op.mapR, Op.obj]
  have hno_rel : ∀ e, W.rel e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [rel, acc?, h, Op.mapR, Op.rel]
  have hno_fence : ∀ e t r k f, W.ev e ≠ .own t r k (.fence f) := fun e t r k f he => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> rw [h] at he <;> cases he
  have hproxy : ∀ e, W.proxy e = .generic := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [proxy, h]
  have hno_scFence : ∀ e, ¬ W.ScFence e := fun e ⟨_, _, _, _, he⟩ => hno_fence _ _ _ _ _ he
  have hno_sync : ∀ a b, ¬ W.Sync a b := fun a b h => by
    rcases h.1 with hsc | ⟨w, _, hrel, _, _⟩
    · exact hsc
    · have := hrel.1; rw [hno_rel] at this; cases this
  have hno_pipe : ∀ a b, ¬ W.Pipe a b := fun a b ⟨_, _, _, _, hi, _⟩ => by
    have := hi.1; rw [hno_issue] at this; cases this
  have hno_issueEdge : ∀ a b, ¬ W.IssueEdge a b := fun a b h => by
    have := h.2; rw [hno_issue] at this; cases this
  have hno_comp : ∀ a b, ¬ W.CompletedBy a b := fun a b h => by
    rcases h.2 with ⟨⟨i, hi, _⟩, _⟩ | ⟨_, _, hi, _⟩
    · rw [hno_issue] at hi; cases hi
    · have := hi.1; rw [hno_issue] at this; cases this
  have hno_enables : ∀ a b, ¬ W.Enables a b := fun a b h => by
    rcases h with ⟨hw, _, _⟩ | hi | ⟨hc, _⟩
    · rcases hw with hb | ⟨x, hc⟩
      · rw [hno_blocks] at hb; cases hb
      · exact hno_comp x a hc
    · rw [hno_issue] at hi; cases hi
    · exact hno_comp a b hc
  have hno_carried : ∀ u v, ¬ W.CarriedBy u v := by
    intro u v hc
    rcases hc with hcomp | ⟨f, _, hsync⟩ | ⟨_, c, hcomp, _⟩
    · exact hno_comp u v hcomp
    · exact hno_sync f v hsync
    · exact hno_comp u c hcomp
  -- every relation follows the step order
  have hpo : ∀ a b, W.po a b → S.rank a < S.rank b := by
    rintro (la | ⟨i₁, h₁⟩) (lb | ⟨i₂, h₂⟩) ⟨_, _, _, _, _, _, _, ha, hb, hord⟩
    · simp [W, witness, events] at ha
    · simp [W, witness, events] at ha
    · simp [W, witness, events] at hb
    · simp only [W, witness, events] at ha hb
      injection ha with _ hr1 hk1 _; injection hb with _ hr2 hk2 _
      subst hr1; subst hr2; subst hk1; subst hk2
      rcases hord with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact Nat.succ_lt_succ hlt
      · omega
  have hrf_lt : ∀ a l b, W.rf a l b → S.rank a < S.rank b := by
    rintro a l (u | ⟨i,h⟩) ⟨rfl, hr, _⟩
    · simp [Reads, acc?, events] at hr
    · exact Nat.succ_pos _
  have hco_lt : ∀ a b, W.co a b → S.rank a < S.rank b := by
    rintro (l | i) (u | j) ⟨⟨_, _, h⟩, hn, _⟩
    · exact (hn ⟨_, _, rfl⟩).elim
    · exact Nat.succ_pos _
    · cases h
    · cases h
  have hcom : ∀ a b, W.Com a b → S.rank a < S.rank b := by
    intro a b h
    rcases h with ⟨l, h⟩ | h | ⟨w, l, hr, hin, _, hc⟩
    · exact hrf_lt _ _ _ h
    · exact hco_lt _ _ h
    · exact (S.no_write_read hex (fun _ => List.prefix_refl _) hc.2.2.1 hc.2.1
        (hwf.rf_wf _ _ _ hr).2.1 hin (hwf.rf_wf _ _ _ hr).2.2.2).elim
  have hbase : ∀ u v, W.BaseEdge u v → S.rank u < S.rank v := by
    intro u v he
    rcases he with hcpo | ⟨hsync, _⟩ | hpipe | ⟨hie, _⟩
    · exact hpo u v hcpo.1
    · exact (hno_sync u v hsync).elim
    · exact (hno_pipe u v hpipe).elim
    · exact (hno_issueEdge u v hie).elim
  have hpath : ∀ u v, W.BasePath u v → S.rank u < S.rank v := by
    intro u v h
    induction h with
    | single e => exact hbase _ _ e
    | tail _ e ih => exact Nat.lt_trans ih (hbase _ _ e)
  have hcauseB : ∀ u v, W.BaseCause u v → S.rank u ≤ S.rank v := by
    intro u v ⟨s, i, hcar, hie, hbp⟩
    obtain rfl : u = s := by cases hcar with | refl => rfl | single h => exact (hno_carried _ _ h).elim
    obtain rfl : i = v := by cases hie with | refl => rfl | single h => exact (hno_issueEdge _ _ h).elim
    cases hbp with
    | refl => exact le_rfl
    | single h => exact (hpath _ _ h).le
  have hpp : ∀ u v, W.ProxyPreserved u v → S.rank u ≤ S.rank v := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hbc, _⟩ | ⟨hne, _⟩
    · exact hcauseB u v hbc
    · exact absurd ((hproxy u).trans (hproxy v).symm) hne
  have go : ∀ {R : WitnessEv S → WitnessEv S → Prop}, (∀ a b, R a b → ∃ l, W.rf a l b) →
      ∀ u v, Relation.TransGen R u v → S.rank u ≤ S.rank v := by
    intro R hR u v h
    induction h with
    | single e => obtain ⟨l, e⟩ := hR _ _ e; exact (hrf_lt _ _ _ e).le
    | tail _ e ih => obtain ⟨l, e⟩ := hR _ _ e; exact ih.trans (hrf_lt _ _ _ e).le
  have hobs : ∀ u v, W.Obs u v → S.rank u ≤ S.rank v := by
    intro u v h
    rcases h with h | ⟨h, _⟩
    · exact go (fun _ _ h => h.1) u v h
    · exact go (fun _ _ h => h.1) u v h
  have hcause : ∀ u v, W.Cause u v → S.rank u ≤ S.rank v := by
    intro u v h
    rcases h with h | ⟨z, h1, h2⟩ | ⟨_, hobj, _⟩
    · exact hpp u v h
    · exact (hobs u z h1).trans (hpp z v h2)
    · rw [hno_obj] at hobj; cases hobj
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hcy
    have hstep : ∀ a b, (W.Dep a b ∨ W.Enables a b) → S.rank a < S.rank b := by
      intro a b h
      rcases h with hdep | hen
      · rcases hdep with ⟨i_w, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | ⟨l, hrf⟩
        · have : W.issueOf b = some i_w := by simp [issueOf, h]
          rw [hno_issue] at this; cases this
        · have := h.1; rw [hno_issue] at this; cases this
        · rw [hno_issue] at h; cases h
        · exact hrf_lt a l b hrf
      · exact (hno_enables a b hen).elim
    have : ∀ u v, Relation.TransGen (fun a b => W.Dep a b ∨ W.Enables a b) u v → S.rank u < S.rank v := by
      intro u v h
      induction h with
      | single e => exact hstep _ _ e
      | tail _ e ih => exact Nat.lt_trans ih (hstep _ _ e)
    exact Nat.lt_irrefl _ (this x x hcy)
  · intro r a ha hbl
    have : W.blocks r = true := by unfold blocks; rw [ha]; exact hbl
    rw [hno_blocks] at this; cases this
  · intro a b _ _ h1 h2
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hcom a b h1) (hcause b a h2))
  · intro x h; exact Nat.lt_irrefl _ (hpath x x h)
  · intro w l r hrf
    refine ⟨fun hw => ?_, fun u _ hsrc hu => ?_⟩
    · change W.Writes r at hw
      rcases hkind r with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
        have hr := (hwf.rf_wf _ _ _ hrf).2.1 <;>
        simp [Writes, Reads, acc?, h, Op.mapR, Op.writes, Op.reads] at hr hw
    · apply hu.2.1
      rcases hsrc with h | ⟨_, h⟩
      · exact h.1
      · rw [h.1]; exact ⟨_, _, rfl⟩
  · intro Sub _ x hcy
    have lift : ∀ y z : Sub, Relation.TransGen (fun a b : Sub => W.po a b ∨ W.Com a b) y z →
        S.rank y.1 < S.rank z.1 := by
      intro y z h
      have hs : ∀ a b, (W.po a b ∨ W.Com a b) → S.rank a < S.rank b := fun a b h => h.elim (hpo a b) (hcom a b)
      induction h with
      | single e => exact hs _ _ e
      | tail _ e ih => exact Nat.lt_trans ih (hs _ _ e)
    exact Nat.lt_irrefl _ (lift x x hcy)

end Spec

end PtxSym.Grid
