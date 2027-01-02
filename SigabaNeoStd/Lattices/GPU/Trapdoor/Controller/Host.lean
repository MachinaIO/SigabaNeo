import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Stages
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Streams

/-! # Bounded CUDA host control for the full finite tape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- The sole observation used by the retry loop is the proposal status.
The continuation receives the bank returned by this request, including
all persistent workspace data. -/
inductive Sampler (s : Shape) where
  | done (x : Result s.outBytes)
  | call (q : Stage s) (B : Bank) (k : Bank → Sampler s)

namespace Sampler

variable {s : Shape} {u : Buffers}

def value (u : Buffers) : Sampler s → Result s.outBytes
  | .done x => x
  | .call q B k => value u (k (q.value u B))

noncomputable def program (u : Buffers) : Sampler s → LaunchPlan (Result s.outBytes)
  | .done x => .pure x
  | .call q B k =>
    .bind (launch u SampleOp.artifact (q.calls u) B) (fun C => program u (k C))

theorem correct (h : Setup s .sample u) (p : Sampler s) :
    Matches sampleImages (p.program u) (p.value u) := by
  induction p with
  | done x => exact .pure x
  | call q B k ih =>
    rw [program,value]
    exact ((q.runs h B).matches sample_member).bind (ih _)

def status (s : Shape) (B : Bank) := B.word 3 s.drawStatus 4

def complete (s : Shape) (coins : Stream) (attempts rounds : ℕ) (B : Bank) : Sampler s :=
  if status s B = 0 then
    .call .finish (onlineStart s B coins) fun C =>
      .done (sampleResult s (C.burn s.onlineWords) (C.word 6 s.outStatus 4) attempts rounds)
  else .done (sampleResult s (invalidate s B) (status s B) attempts rounds)

/-- A request for more precision uses the current proposal, including
the saved uniform variate. There is no coin callback on this path. -/
def refine (s : Shape) (k : ℕ → Bank → Sampler s) :
    (n : ℕ) → n ≤ s.sampling.refinements → ℕ → Bank → Sampler s
  | 0, _, count, B => k count B
  | n+1, room, count, B =>
    if status s B = 5 then
      let i : Fin s.sampling.refinements :=
        ⟨s.sampling.refinements-(n+1),by omega⟩
      .call (.refine i) B (refine s k n (by omega) (count+1))
    else k count B

/-- Only the retry code advances to a fresh proposal. The final online
segment has a fixed offset even if the first proposal is accepted. -/
def attempts (s : Shape) (coins : Stream) : ℕ → ℕ → ℕ → Bank → Sampler s
  | 0, used, rounds, B => complete s coins used rounds B
  | n+1, used, rounds, B =>
    .call .propose (drawStart s B coins used) fun C =>
      refine s (fun r D =>
        if status s D = 4 then attempts s coins n (used+1) r D
        else complete s coins (used+1) r D)
        s.sampling.refinements le_rfl rounds (C.burn s.perturbWords)

def sample (s : Shape) (coins : Stream) (B : Bank) :=
  attempts s coins s.sampling.proposals 0 0 B

theorem positive (h : Setup s .sample u) (coins : Stream) (B : Bank) :
    0 < ((sample s coins B).program u).count (fun _ => 1) := by
  have pos := h.shape.sampling.proposals
  unfold sample
  cases e : s.sampling.proposals with
  | zero => omega
  | succ n =>
    rw [attempts,program,LaunchPlan.count]
    refine Nat.add_pos_left ((Sample.propose_run h _).positive ?_) _
    exact List.cons_ne_nil _ _

end Sampler

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
