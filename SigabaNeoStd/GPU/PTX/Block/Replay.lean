import SigabaNeoStd.GPU.PTX.Block.Advance
import SigabaNeoStd.GPU.PTX.Resident

/-! # Replay of interleaved schedules

A schedule records the issuing lane and any implementation-defined register
choice. Loads, writes, branches, barriers and shuffles are determined by the
decoded image and current state. Replay enumerates precisely the reachable
states, including schedules which stop before all lanes have returned.
-/

namespace PtxSym.Block.Eval

variable {T : Type} [DecidableEq T] {P : Machine T} {x y z : State T} {n : ℕ}
  {F : State T → Prop}

abbrev Schedule (T : Type) := List (T × Request)

def replay (people : Roster P) : State T → Schedule T → Option (State T)
  | s, [] => some s
  | s, (t,r)::tail => do
    let (_,u) ← advance people s t r
    replay people u tail

abbrev Reach (P : Machine T) :=
  Relation.ReflTransGen fun a b => ∃ e, Next P a e b

theorem replay_sound {people : Roster P} {path : Schedule T}
    (h : replay people x path = some y) : Reach P x y := by
  induction path generalizing x with
  | nil => simp [replay] at h; subst y; exact .refl
  | cons head tail ih =>
    obtain ⟨t,r⟩ := head
    obtain ⟨⟨m,u⟩,one,rest⟩ := Option.bind_eq_some_iff.mp h
    exact .head ⟨_,sound one⟩ (ih rest)

theorem replay_iff (people : Roster P) (cov : Supported P) :
    (∃ path, replay people x path = some y) ↔ Reach P x y := by
  refine ⟨fun ⟨_,h⟩ => replay_sound h,fun h => ?_⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl⟩
  | head first _ ih =>
    obtain ⟨⟨t,m⟩,one⟩ := first
    obtain ⟨r,eq⟩ := complete people cov one
    obtain ⟨tail,rest⟩ := ih
    exact ⟨(t,r)::tail, by simp [replay,eq,rest]⟩

omit [DecidableEq T] in
theorem total_of_reach (h : Total P n (fun v => Ended P v ∧ F v) x) (path : Reach P x y) :
    Total P n (fun v => Ended P v ∧ F v) y := by
  induction path with
  | refl => exact h
  | tail _ last ih =>
    obtain ⟨e,one⟩ := last
    cases ih with
    | done post => exact (post.1.stopped _ _ one).elim
    | more _ _ go => exact go _ _ one

theorem finished_of_replay {people : Roster P} {path : Schedule T}
    (h : Total P n (fun v => Ended P v ∧ F v) x)
    (played : replay people x path = some y) (end' : Ended P y) : F y := by
  cases total_of_reach h (replay_sound played) with
  | done post => exact post.2
  | more enabled _ _ =>
    obtain ⟨_,_,v⟩ := enabled
    exact (end'.stopped _ _ v).elim

theorem replay_of_total (people : Roster P) (cov : Supported P)
    (h : Total P n F x) : ∃ path y, replay people x path = some y ∧ F y := by
  induction h with
  | @done s h => exact ⟨[],s,rfl,h⟩
  | more enabled _ _ ih =>
    obtain ⟨⟨t,m⟩,s,v⟩ := enabled
    obtain ⟨r,eq⟩ := complete people cov v
    obtain ⟨tail,y,rest,post⟩ := ih (t,m) s v
    exact ⟨(t,r)::tail,y,by simp [replay,eq,rest],post⟩

end PtxSym.Block.Eval

namespace SigabaNeo.Hardware.PTX
open PtxSym.Block PtxSym.Block.Eval Lachesis.Front
variable {image : Artifact} {ℓ : KLaunch} {n : ℕ} {after : Contents ℓ.allocs} {d : KDecoded}

/-- An execution certificate yields a concrete replay for the same decoded
image and exact memory. Every replay reaching exit has the same result. -/
theorem Resident.replay (h : Resident image ℓ n after) (de : decodeEntry image = some d)
    (cov : Eval.Supported (ℓ.prog d)) :
    (∃ path y, Eval.replay (roster ℓ d) (initial (ℓ.prog d)) path = some y ∧
      Ended (ℓ.prog d) y ∧ Contents.Handoff after y.mem) ∧
    (∀ path y, Eval.replay (roster ℓ d) (initial (ℓ.prog d)) path = some y →
      Ended (ℓ.prog d) y → Contents.Handoff after y.mem) := by
  obtain ⟨d',de',_,_,_,h⟩ := h
  cases Option.some.inj (de.symm.trans de')
  exact ⟨replay_of_total _ cov h,fun _ _ v => finished_of_replay h v⟩

end SigabaNeo.Hardware.PTX
