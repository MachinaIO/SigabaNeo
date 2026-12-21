import PE.ExpLUT.Practical.Reliability.CalendarSingleLoop

/-! Every sequence of active destinations preserves the single-lane result for ordinary reservations and five-candidate retries. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
namespace Scalar.LoopSpec
open Batch
set_option maxRecDepth 2800

variable {α : Type} {r idx : ℕ} {p : Provider} {ids : Ids} {z : Buffers r}
    {a : LoopSpec} {job : Heap → ℕ → Status α} {src : ℕ → Status α}

def Implements (a : LoopSpec) (l : List Packet) (idx : ℕ)
    (job : Heap → ℕ → Status α) (src : ℕ → Status α) :=
  ∀ (h : Heap) (lane t : ℕ), t < 128*a.candidates → a.loaded l idx t h lane →
    job h lane = src t ∧ src t ≠ .fault

theorem loop_eq (hp : Realizes p ids z) (ha : a.Fits r)
    (hi : idx < a.jobs) (ok : a.Implements (Bus.stage z a.stage) idx job src)
    (next : ℕ → ℕ → ℕ) (fuel : ℕ) {t lane : ℕ} {h : Heap}
    (ht : t < 128*a.candidates) (hh : a.loaded (Bus.stage z a.stage) idx t h lane) :
    a.loop p ids r idx job next fuel h lane t =
      some (Batch.single (a.control src) fuel t) := by
  induction fuel generalizing t lane h with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hj,he⟩ := ok h lane t ht hh
    rw [loop,Batch.single,control,ite_eq_right ht.not_ge]
    rw [hj]
    cases hb : a.transition t (src t) with
    | done => rfl
    | abort => cases e : src t <;> first | rfl | exact (he e).elim
    | again u =>
      dsimp only
      split
      · rename_i hx
        rw [ended _ _ _ _ hx]
      · rename_i hx
        obtain ⟨m,hm,hq⟩ := refresh_ok hp ha hi hh (next n lane) (lt_of_not_ge hx)
        rw [hm,Option.bind_some]
        exact ih (lt_of_not_ge hx) hq

theorem initial (hp : Realizes p ids z) (ha : a.Fits r)
    {start count : ℕ} (hc : 0 < count) (hs : start+count ≤ a.jobs) :
    ∃ m, read p r ⟨a.stage,ids a.stage,a.area.first start count⟩ = .ok m ∧
      ∀ i : Fin count, a.loaded (Bus.stage z a.stage) (start+i.val) 0 m i.val := by
  have hg := ha.2.2 _ ha.1
  have hz : a.area.shifted (a.gap 0) = a.area := by simp [ha.2.1,Region.shifted]
  rw [hz] at hg
  obtain ⟨m,hm,he⟩ := Region.initialize_tile hp hg hc hs
  refine ⟨m,hm,fun i => ?_⟩
  rw [loaded,Nat.zero_div,ha.2.1]
  exact he i

theorem started (hp : Realizes p ids z) (ha : a.Fits r)
    {start count : ℕ} (hc : 0 < count) (hs : start+count ≤ a.jobs)
    (i : Fin count) (ok : a.Implements (Bus.stage z a.stage) (start+i.val) job src)
    (next : ℕ → ℕ → ℕ) :
    ∃ m, read p r ⟨a.stage,ids a.stage,a.area.first start count⟩ = .ok m ∧
      a.loop p ids r (start+i.val) job next (128*a.candidates) m i 0 =
        some (Batch.single (a.control src) (128*a.candidates) 0) := by
  obtain ⟨m,hm,he⟩ := initial hp ha hc hs
  exact ⟨m,hm,loop_eq hp ha (by omega) ok next _ (Nat.mul_pos (by decide) ha.1) (he i)⟩

#print axioms loop_eq
#print axioms started
end Scalar.LoopSpec
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
