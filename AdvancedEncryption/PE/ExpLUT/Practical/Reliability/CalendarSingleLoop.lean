import PE.ExpLUT.Practical.Reliability.CalendarPayload
import PE.ExpLUT.Practical.Reliability.CalendarReceive

/-! A native single-draw lane refreshes one or three words. Distinguish the sampler abort from the external provider and arithmetic errors. -/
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
namespace Scalar
open Batch
set_option maxRecDepth 2800

variable {α : Type}

/-- One draw per lane, with either a single reservation or five
independent reservations. Only an extension cutoff jumps over trials. -/
structure LoopSpec where
  stage : Domain
  base : ℕ
  width : ℕ
  jobs : ℕ
  candidates : ℕ
  gap : ℕ → ℕ

namespace LoopSpec
def area (a : LoopSpec) : Region := ⟨a.base,a.width,1,a.jobs⟩
def slice (a : LoopSpec) (t : ℕ) := a.area.shifted (a.gap (t/128))
def Fits (a : LoopSpec) (r : ℕ) :=
  0 < a.candidates ∧ a.gap 0 = 0 ∧
    ∀ c, c < a.candidates → (a.area.shifted (a.gap c)).Fits (limit r a.stage)
def loaded (a : LoopSpec) (l : List Packet) (i t : ℕ) (h : Heap) (lane : ℕ) :=
  a.area.represents l h lane i (fun _ => (a.gap (t/128),t%128))

/-- Each native job returns a status. The abstraction describes successful
words, an ordinary retry, a draw outside the cutoff, or a hard fault. -/
inductive Status (α : Type) where
  | ok (v : α)
  | next
  | cutoff
  | fault

def transition (a : LoopSpec) (k : ℕ) : Status α → Action ℕ α
  | .ok v => .done v
  | .next => .again (k+1)
  | .cutoff => if a.candidates = 1 then .abort else .again ((k/128+1)*128)
  | .fault => .abort

def control (a : LoopSpec) (src : ℕ → Status α) (t : ℕ) :=
  if t ≥ 128*a.candidates then Action.abort else a.transition t (src t)

def refresh (a : LoopSpec) (p : Provider) (ids : Ids) (r idx lane dst t : ℕ) (h : Heap) :=
  receive (read p r ⟨a.stage,ids a.stage,(a.slice t).again idx 0 (t%128)⟩) (a.area.replace h lane dst (⟨0,Nat.zero_lt_one⟩))

def loop (a : LoopSpec) (p : Provider) (ids : Ids) (r idx : ℕ)
    (job : Heap → ℕ → Status α) (next : ℕ → ℕ → ℕ) :
    ℕ → Heap → ℕ → ℕ → Option (Option α)
  | 0,_,_,_ => some none
  | fuel+1,h,lane,t =>
    let response := job h lane
    match a.transition t response with
    | .done v => some (some v)
    | .abort => match response with | .fault => none | _ => some none
    | .again u =>
      if u ≥ 128*a.candidates then some none else
      (a.refresh p ids r idx lane (next fuel lane) u h).bind fun m =>
        a.loop p ids r idx job next fuel m (next fuel lane) u

variable {r idx lane t : ℕ} {p : Provider} {ids : Ids} {z : Buffers r}
    {a : LoopSpec} {h : Heap}

theorem refresh_ok (hp : Realizes p ids z) (ha : a.Fits r)
    (hi : idx < a.jobs) (hh : a.loaded (Bus.stage z a.stage) idx t h lane)
    (dst : ℕ) {u : ℕ} (hu : u < 128*a.candidates) :
    ∃ m, a.refresh p ids r idx lane dst u h = some m ∧
      a.loaded (Bus.stage z a.stage) idx u m dst := by
  have hc : u/128 < a.candidates := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr
    (by rw [Nat.mul_comm];exact hu)
  let k : Fin a.area.draws := ⟨0,Nat.zero_lt_one⟩
  obtain ⟨data,hd,hrep,_⟩ := Region.refresh hp (ha.2.2 _ hc) hh hi k (Nat.mod_lt u (by decide : 0 < 128)) dst
  have he : Function.update (fun _ : Fin a.area.draws => (a.gap (t/128),t%128)) k
        (a.gap (u/128),u%128) = fun _ => (a.gap (u/128),u%128) := by
    funext j
    have hj : j = k := Subsingleton.elim (α:=Fin 1) j k
    rw [hj,Function.update_self]
  rw [he] at hrep
  exact ⟨_,receive_ok (a.area.replace h lane dst k) hd,hrep⟩

theorem ended (a : LoopSpec) (src : ℕ → Status α) (n u : ℕ) (h : u ≥ 128*a.candidates) :
    Batch.single (a.control src) n u = none := by
  cases n with
  | zero => rfl
  | succ n => rw [Batch.single,control,ite_eq_left h]

#print axioms refresh_ok
end LoopSpec
end Scalar
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
