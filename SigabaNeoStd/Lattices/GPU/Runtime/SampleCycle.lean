import SigabaNeoStd.Lattices.GPU.Runtime.SampleStatus

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {C : List PInstr} {t : p.Id} {i : ℕ} {bad : ℕ → Bool}
  {M : Mem} {R W : Loc → Prop} {f owner : ℕ → ℕ} {c : Cycle}

open Jobs
theorem cycle (d : Device p P L C) (free : independent C) (valid : c.Valid p C)
    (pos : 0 < p.work) (limit : p.work < 2^62) (bound : ∀ k < p.count, owner k < p.work)
    (boot : ∀ t R W, Accesses P.init P.init R →
      Through P t R W P.init (p.start t) P.init (c.head p (p.index t)))
    (body : ∀ t i, i < p.work → ∀ M R W, Accesses P.init M R →
      (∀ l, (Jobs.gather owner bound).owns i l → W l) →
      ∃ N, Atomic P t target R W M (c.body i) N (c.test p (DoubleWord.plus i p.step))
        (bad i).toNat ∧ Emitted p f P.init M R ((Jobs.gather owner bound).owns i)
          (fun k => k < p.count ∧ owner k = i) N) :
    Executes P p.call.outputBytes (status p.work bad) (fun _ => (p.output f).encode) := by
  let g := Jobs.gather owner bound
  refine grid (g:=g) d free pos ?_ ?_
  · rintro _ _ _ ⟨_,_,_,_,_,rfl⟩ ⟨_,_,e⟩
    cases e
  intro t
  suffices ∀ fuel i M, p.work ≤ i+fuel → i%p.step = p.index t →
      Atomic P t target (g.read t) (g.write t) P.init (p.start t) M (c.head p i) (lane bad t i) →
      Accesses P.init M (g.read t) → g.Done f 0 t i M →
      ∃ N, Local P g bad t N ∧ g.Done f 0 t p.work N by
    refine this p.work _ P.init (Nat.le_add_left ..) (Nat.mod_eq_of_lt (p.index_lt t)) ?_
      (g.initialAccess _ _) (g.initial _ _ _ _)
    rw [lane_begin]
    exact (boot t _ _ (g.initialAccess _ _)).atomic
  intro fuel
  induction fuel
  all_goals
    intro i M lim eq run access done
    by_cases stop : p.work ≤ i
    · rw [Cycle.head,ite_eq_right (Nat.not_lt_of_le stop),lane_end _ _ stop] at run
      exact ⟨M,run.exit (path:=.exit) (d.regs t) (d.code t) ⟨valid.stop,rfl,rfl⟩,
        fun j hj h => done j hj (h.trans_le stop)⟩
  · omega
  · rename_i fuel ih
    have hi : Active t i := ⟨by omega,eq⟩
    obtain ⟨N,path,out⟩ := body t i hi.1 M _ (g.write t) access (fun l w => ⟨i,hi,w⟩)
    have b := p.step_pos pos
    refine ih (i+p.step) N (by omega) (by rw [Nat.add_mod_right,eq]) ?_ out.access
      (g.advance hi done ?_ out.frame)
    · rw [Cycle.head,ite_eq_left hi.1] at run
      rw [Regs.succ hi.1 limit] at path
      rw [← lane_next bad pos hi]
      have := p.step_lt
      exact (run.chain path).step (Cycle.back valid (d.code t) limit (by omega))
    · rintro l ⟨k,hk,e,w⟩;exact out.hit k ⟨hk,e⟩ l w

end SigabaNeo.Lattices.GPU.Runtime.Sample
