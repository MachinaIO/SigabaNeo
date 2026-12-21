import PE.ExpLUT.Practical.Reliability.CalendarPairStatus
import PE.ExpLUT.Practical.Reliability.CalendarReceive

/-! The native paired job executes up to two bounded counters, refreshing a single triple in place after each rejection. -/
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
namespace Gadget
open Twin
set_option maxRecDepth 2800

/-- The host retains the original index when a lane moves in a new wave.
The next position may depend on every other status in the tile. -/
abbrev Route := ℕ → ℕ → ℕ

def region (j : ℕ) := Region.pair j lanes

def refill (p : Provider) (ids : Ids) (r j : ℕ) (i : Twin.Lane) (m : Heap)
    (lane dst : ℕ) (which : Fin 2) (t : ℕ) :=
  receive (read p r ⟨.key,ids .key,(region j).again (rank i) which t⟩) ((region j).replace m lane dst which)

/-- Outer none covers a transport or arithmetic failure. Inner none is
the sampler's 128-trial exhaustion. -/
def run (p : Provider) (ids : Ids) (r j : ℕ) (i : Twin.Lane)
    (v : Compact.R calendar) (next : Route) :
    ℕ → Heap → ℕ → ℕ → ℕ → Option (Option Z)
  | 0,_,_,_,_ => some none
  | fuel+1,m,lane,u,w =>
    let dst := next fuel lane
    match kernel v i m lane with
    | .arithmetic => none
    | .done t y => some (some (t,y))
    | .one =>
      if u+1 ≥ 128 then some none else
      (refill p ids r j i m lane dst 0 (u+1)).bind
        (fun h => run p ids r j i v next fuel h dst (u+1) w)
    | .two =>
      if w+1 ≥ 128 then some none else
      (refill p ids r j i m lane dst 1 (w+1)).bind
        (fun h => run p ids r j i v next fuel h dst u (w+1))

variable {r j lane u w : ℕ} {p : Provider} {ids : Ids} {z : Buffers r} {m : Heap}
    {i : Twin.Lane}

def live (l : List Packet) (j : ℕ) (i : Twin.Lane) (m : Heap) (lane u w : ℕ) :=
  (region j).represents l m lane (rank i) (Region.pairTimes u w)

theorem update_values (u w t : ℕ) (k : Fin 2) :
    Function.update (Region.pairTimes u w) k (0,t) =
      Region.pairTimes (if k = 0 then t else u) (if k = 1 then t else w) := by
  funext i
  fin_cases i <;> fin_cases k <;> simp [Region.pairTimes]

theorem refreshed (hp : Realizes p ids z) (ha : (region j).Fits (limit r .key))
    (hm : live (stage z .key) j i m lane u w)
    (dst : ℕ) (k : Fin 2) {t : ℕ} (ht : t < 128) :
    ∃ h, refill p ids r j i m lane dst k t = some h ∧
      live (stage z .key) j i h dst (if k = 0 then t else u) (if k = 1 then t else w) := by
  have he : (region j).shifted 0 = region j := by simp [Region.shifted]
  have hs : ((region j).shifted 0).Fits (limit r .key) := he.symm ▸ ha
  obtain ⟨data,hd,hc,_⟩ := Region.refresh hp hs hm (rank i).isLt k ht dst
  rw [he] at hd
  refine ⟨(region j).replace m lane dst k data,?_,?_⟩
  · exact receive_ok _ hd
  · rw [live,← update_values]
    exact hc

theorem ended_pair {α β : Type} (a : ℕ → Option α) (b : α → ℕ → Option β)
    (n u w : ℕ) (h : u ≥ 128 ∨ w ≥ 128) :
    Batch.single (Batch.pair a b) n (u,w) = none := by
  cases n with
  | zero => rfl
  | succ n =>
    have h₀ : Batch.pair a b (u,w) = .abort := ite_eq_left h
    rw [Batch.single,h₀]

theorem ended (l : List Packet) (v : Compact.R calendar) (j : ℕ) (i : Twin.Lane)
    (n u w : ℕ) (h : u ≥ 128 ∨ w ≥ 128) :
    Batch.single (process l v j i) n (u,w) = none := by
  unfold process
  exact ended_pair _ _ _ _ _ h

theorem extent (z : Buffers r) (ha : (region j).Fits (limit r .key)) :
    j+calendar.n*calendar.tau*384 ≤ (stage z .key).length := by
  rw [stage_length]
  exact (Region.pair_fits j lanes _).mp ha

#print axioms refreshed
#print axioms ended
end Gadget
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
