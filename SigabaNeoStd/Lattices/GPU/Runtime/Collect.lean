import SigabaNeoStd.Lattices.GPU.Runtime.Jobs
import SigabaNeoStd.Lattices.GPU.Runtime.Device

namespace SigabaNeo.Lattices.GPU.Runtime.Jobs
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-! Combine disjoint private stores for interleaved execution. The final
memory keeps the actual initialized bytes wherever no lane had ownership,
including unused scratch space and the guard bytes of the heap. -/

variable {a : ℕ} {p : Invocation a} {g : Jobs p} {P : Machine p.Id}
  {L : PtxHeapLayout a 1} {C : List PInstr} {t : p.Id} {f : ℕ → ℕ}
  {status : UInt32} {i : ℕ} {M N : Mem}

noncomputable def merge (g : Jobs p) (A : Mem) (m : p.Id → Mem) : Mem := by
  classical
  exact fun l => if h : ∃ u, g.write u l then m h.choose l else A l

theorem merge_at {m : p.Id → Mem} (A : Mem) {l : Loc} (h : g.write t l) :
    g.merge A m l = m t l := by
  have u : ∃ t, g.write t l := ⟨t,h⟩
  rw [merge,dite_eq_left u,g.unique u.choose_spec (Or.inr h)]

theorem merge_outside {m : p.Id → Mem} (A : Mem) {l : Loc} (h : ∀ t, ¬g.write t l) :
    g.merge A m l = A l := by
  rw [merge,dite_eq_right (not_exists.mpr h)]

theorem readback {prior : UInt32} {x : State p.Id} {m : p.Id → Mem} {A : Mem}
    (pos : 0 < p.work) (finish : ∀ t, g.Done f prior t p.work (m t))
    (out : ∀ j < p.width*p.count, x.mem (.heap 6 j) = g.merge A m (.heap 6 j))
    (word : ∀ j < 4, x.mem (.heap 5 j) = .num (bits status.toNat (8*j) 8)) :
    Readback x p.call.outputBytes status (fun _ => (p.output f).encode) := by
  refine ⟨word,fun k => ⟨Buffer.size_encode _,?_⟩⟩
  intro j hj
  fin_cases k
  obtain ⟨t,i,hi,hl⟩ := g.covers pos hj
  have post := finish t i hi hi.1 _ hl (.inr ⟨0,j,hj,by simp⟩)
  exact (out j hj).trans ((merge_at _ ⟨i,hi,hl⟩).trans post)

theorem grid (d : Device p P L C) (free : independent C)
    (pos : 0 < p.work) (stat : status = 0 ∨ ∀ j < 4, ∃ i < p.work, g.owns i (.heap 5 j))
    (runs : ∀ t, ∃ m, Retired P t (g.read t) (g.write t) P.init (P.env t).start m ∧
      g.Done f status t p.work m) :
    Executes P p.call.outputBytes status (fun _ => (p.output f).encode) := by
  classical
  choose m run finish using runs
  have total : Total P 1 (fun x => Ended P x ∧ x.mem = g.merge P.init m) (Block.initial P) := by
    apply Segment.grid (read:=g.read) (write:=g.write) d.code free
    · intro t
      obtain ⟨z,seg,stop⟩ := run t
      rw [d.code] at stop
      exact ⟨m t,z,seg,stop,fun l h => (merge_at _ h).symm⟩
    · exact fun _ _ => Or.inr
    · exact fun _ _ _ => g.unique
    · exact fun _ _ h => (g.permission (P:=P) h).1
    · exact fun _ h => merge_outside _ h
  refine total.mono (fun x h => ⟨h.1,readback (A:=P.init) pos finish (fun _ _ => by rw [h.2]) ?_⟩)
  intro j hj
  rw [h.2]
  by_cases seen : ∃ t, g.write t (.heap 5 j)
  · obtain ⟨t,i,hi,hl⟩ := seen
    rw [merge_at (t:=t) _ ⟨i,hi,hl⟩]
    exact finish t i hi hi.1 _ hl (.inl ⟨j,hj,by simp⟩)
  rw [merge_outside _ (not_exists.mp seen)]
  rcases stat with rfl|hit
  · exact (d.zero _ hj).trans (by simp [bits])
  · obtain ⟨k,hk,own⟩ := hit _ hj
    obtain ⟨t,h⟩ := locate pos hk
    exact (seen ⟨t,k,h,own⟩).elim

/-- One completed iteration advances the live-register invariant, the
output prefix and the read-only memory invariant by the same stride. -/
def Iteration (g : Jobs p) (P : Machine p.Id) (t : p.Id) (f : ℕ → ℕ) (status : UInt32)
    (i : ℕ) (s z : Thread) :=
  ∀ M, Accesses P.init M (g.read t) → g.Done f status t i M →
    ∃ N, Through P t (g.read t) (g.write t) M s N z ∧ Accesses P.init N (g.read t) ∧
      g.Done f status t (i+p.step) N

theorem single {s z : Thread} {k : ℕ} (hi : Active t i) (hk : k < p.count)
    (owns : g.owns i = bytes 6 (p.width*k) p.width) {v : ℕ}
    (val : v%2^(8*p.width) = (p.output f).get k)
    (path : ∀ M, Accesses P.init M (g.read t) →
      (∀ l, bytes 6 (p.width*k) p.width l → g.write t l) →
      Through P t (g.read t) (g.write t) M s (Word.put M 6 (p.width*k) p.width v) z) :
    g.Iteration P t f status i s z := by
  intro M access done
  refine ⟨_,path M access (fun l h => ⟨i,hi,owns.symm ▸ h⟩),
    access.put (k:=6) rfl _ _ _,g.advance hi done ?_ ?_⟩
  · rw [owns]
    exact publish hk val M
  · rw [owns]
    exact Word.frame

theorem loop (d : Device p P L C) (pos : 0 < p.work)
    {head : ℕ → Thread} {last : ℕ} (leave : C[last]? = some (none,.exit))
    (boot : Through P t (g.read t) (g.write t) P.init (p.start t) P.init (head (p.index t)))
    (halt : ∀ i, p.work ≤ i → head i = point last [])
    (step : ∀ i, Active t i → g.Iteration P t f status i (head i) (head (i+p.step))) :
    ∃ m, Retired P t (g.read t) (g.write t) P.init (P.env t).start m ∧
      g.Done f status t p.work m := by
  suffices ∀ fuel i M, p.work ≤ i + fuel → i%p.step = p.index t →
      Through P t (g.read t) (g.write t) P.init (p.start t) M (head i) →
      Accesses P.init M (g.read t) → g.Done f status t i M →
      ∃ m, Retired P t (g.read t) (g.write t) P.init (P.env t).start m ∧
        g.Done f status t p.work m from
    this p.work _ P.init (Nat.le_add_left ..) (Nat.mod_eq_of_lt (p.index_lt t)) boot
      (g.initialAccess _ _) (g.initial _ _ _ _)
  intro fuel
  induction fuel
  all_goals
    intro i M limit eq run access complete
    by_cases done : p.work ≤ i
    · rw [halt i done] at run
      exact ⟨M,run.retire (path:=.exit) (d.regs t) (d.code t) ⟨leave,rfl,rfl⟩,
        fun j hj h => complete j hj (lt_of_lt_of_le h done)⟩
  · omega
  · rename_i fuel ih
    obtain ⟨N,path,next,more⟩ := step i ⟨by omega,eq⟩ M access complete
    have := p.step_pos pos
    exact ih (i+p.step) N (by omega) (by rw [Nat.add_mod_right,eq]) (run.chain path) next more

end SigabaNeo.Lattices.GPU.Runtime.Jobs
