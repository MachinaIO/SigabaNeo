import SigabaNeoStd.GPU.PTX.Block.MaximumLane
import SigabaNeoStd.GPU.PTX.Block.Protection

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A group may interleave with other groups updating a common maximum.
All its lanes finish, and every contribution is a lower bound on the word. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {α : Type} [SemilatticeSup α] {w : Target α} {g : T → Prop} {r : ℕ} {cap : α}
  {R W S U : Loc → Prop} {M N : Mem} {x y : State T} {result : T → α}

def halt (P : Machine T) (t : T) (s : Thread) :=
  s.pc = (P.env t).code.length ∧ s.fault = false

def InRange (w : Target α) (cap : α) (x : State T) := ∃ a, w.Has x.mem a ∧ a ≤ cap

structure Outcome (P : Machine T) (g : T → Prop) (w : Target α) (cap : α)
    (result : T → α) (W : Loc → Prop) (N : Mem) (y : State T) : Prop where
  finished : ∀ t, g t → halt P t (y.thread t)
  lower : ∀ t, g t → ∃ a, w.Has y.mem a ∧ result t ≤ a ∧ a ≤ cap
  stores : ∀ l, W l → y.mem l = N l

def Run (P : Machine T) (g : T → Prop) (r : ℕ) (w : Target α) (cap : α) (result : T → α)
    (R W : Loc → Prop) (x : State T) (N : Mem) :=
  ∃ k, ∀ u, Agreement g R x u → InRange w cap u →
    (group P g r w R W cap).Bounded (Outcome P g w cap result W N) k u

section
variable {w : Word} {cap : ℕ} {result : T → ℕ}

theorem Path.run (path : Path P t w R x.mem N (halt P t) (x.thread t) W (result t))
    (free : ∀ l, W l → ¬R l) (sep : ∀ l, W l → ¬w.owns l)
    (apart : ∀ l, w.owns l → ¬R l) (le : result t ≤ cap) :
    Run P (· = t) 0 w cap result R W x N := by
  obtain ⟨k,hk⟩ := path.sound (fun _ => id) free sep apart cap le blank (fun _ a => a.elim) 0
  refine ⟨k,?_⟩
  rintro u eq ⟨b,hb,hi⟩
  refine (hk u ⟨(eq.threads _ rfl).symm,eq.bytes,fun _ a => a.elim,
    b,hb,Nat.zero_le _,hi⟩).map ?_
  intro z h
  refine ⟨by rintro _ rfl;exact h.lane,?_,fun l a => (h.output l (.inr a)).symm⟩
  rintro _ rfl
  simpa only [Nat.zero_max] using h.value

end

theorem Run.lift {r' : ℕ} (h : Run P g r w cap result R W x N) (le : r ≤ r')
    (whole : ∀ t sc, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      ∀ s, reached (P.env t) s sc → ∀ u, g u → part P sc t u) :
    Run P g r' w cap result R W x N := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun u eq init => ((run u eq init).protect (E := group P g r' w R W cap)
    (K := fun _ => True) trivial rfl (fun _ a => ⟨a.1,le_trans a.2 le⟩) ?_
    (fun _ _ => id) (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ _ _ => id)).map (fun _ e => e.1)⟩
  rintro v ⟨⟨t,a⟩,z,⟨ht,ha⟩,hn⟩ ⟨s,b⟩ y ⟨hs,hb⟩ hz
  refine ⟨hs,?_⟩
  change level b ≤ r
  by_contra! bad
  cases b with
  | single => exact Nat.not_lt_zero _ bad
  | meet sc =>
    have j := (hz.2.1 t (whole s sc hs bad hb _ (hz.2.1 s (part_self _ _ _)).2.1 t ht)).2.1
    have eq := Next.rank (t := t) (a := a) (x := v) (y := z) (P := P) hn j
    change level a ≤ r at ha
    rw [eq] at ha
    exact Nat.not_lt_of_le ha bad

end PtxSym.Block.Maximum
