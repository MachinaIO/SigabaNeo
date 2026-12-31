import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lanes

/-!
# One scalar draw by a group of eight lanes

The warp only keeps the first active lane. If it requests more precision,
its three extra words are reserved before any of the other candidates
can be used. A rejected tie starts a fresh ballot at the advanced offset.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Stream
open scoped ENNReal
open Lanes
open Read (attempts)

noncomputable section

variable {α : Type} {m n : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)}
    {next : ℤ → Plan α n} {f : Tape} {s : Stream.Slot ε m μ}

def cursor (f : Tape) (k : ℕ) : Cursor := ⟨attempts,k,f⟩

/-- A winning prefix is in bounds even on the final partial ballot. -/
structure Pick (f : Tape) (s : Stream.Slot ε m μ) (k j : ℕ) : Prop where
  index : winner (cursor f k) s = j
  lane : j < 8
  room : k+j < attempts

/-- A trace returns the sample and the position of the next unread word.
The exhausted position may overshoot after eight inactive lanes. -/
inductive Trace (f : Tape) (s : Stream.Slot ε m μ) : ℕ → Option (ℤ × ℕ) → Prop
  | exhausted {k} (endPos : attempts ≤ k) : Trace f s k none
  | empty {k o} (ok : k < attempts) (no : winner (cursor f k) s = 8)
      (rest : Trace f s (k+8) o) : Trace f s k o
  | direct {k j z} (p : Pick f s k j) (req : probe (cursor f k) s j = .now (some z)) :
      Trace f s k (some (z,k+j+1))
  | short {k j g} (p : Pick f s k j) (req : probe (cursor f k) s j = .tie g)
      (excess : attempts < k+j+1+3) : Trace f s k none
  | accept {k j g z} (p : Pick f s k j) (req : probe (cursor f k) s j = .tie g)
      (room : k+j+1+3 ≤ attempts)
      (yes : g ((cursor f (k+j+1)).take 3) = some z) :
      Trace f s k (some (z,k+j+1+3))
  | retry {k j g o} (p : Pick f s k j) (req : probe (cursor f k) s j = .tie g)
      (room : k+j+1+3 ≤ attempts) (reject : g ((cursor f (k+j+1)).take 3) = none)
      (rest : Trace f s (k+j+1+3) o) : Trace f s k o

theorem trace (f : Tape) (s : Stream.Slot ε m μ) (one : s.words = 1) (k : ℕ) :
    ∃ o, Trace f s k o := by
  by_cases endPos : attempts ≤ k
  · exact ⟨_,.exhausted endPos⟩
  obtain ⟨bound,_,hit⟩ := winner_spec (cursor f k) s
  generalize e : winner (cursor f k) s = j at bound hit
  by_cases no : j = 8
  · obtain ⟨o,rest⟩ := trace f s one (k+8)
    exact ⟨o,.empty (by omega) (e.trans no) rest⟩
  have hj : j < 8 := by omega
  have vote := hit hj
  have room : k+j < attempts := by
    by_contra miss
    have bad : ¬s.words ≤ ((cursor f k).skip (j*s.words)).left := by
      simp only [Cursor.left,Cursor.skip,cursor,one,Nat.mul_one]
      omega
    simp only [probe,bad,↓reduceIte,active] at vote
    contradiction
  have p : Pick f s k j := ⟨e,hj,room⟩
  cases req : probe (cursor f k) s j with
  | now v =>
    cases v with
    | none => rw [req] at vote; contradiction
    | some z => exact ⟨_,.direct p req⟩
  | tie g =>
    by_cases fit : k+j+1+3 ≤ attempts
    · cases answer : g ((cursor f (k+j+1)).take 3) with
      | none =>
        obtain ⟨o,rest⟩ := trace f s one (k+j+1+3)
        exact ⟨o,.retry p req fit answer rest⟩
      | some z => exact ⟨_,.accept p req fit answer⟩
    · exact ⟨_,.short p req (by omega)⟩
termination_by attempts - k
decreasing_by all_goals omega

variable {o : Option (ℤ × ℕ)} {k j : ℕ}

theorem Trace.position {z : ℤ} {l : ℕ} (tr : Trace f s k o)
    (ok : o = some (z,l)) : k < l ∧ l ≤ attempts := by
  induction tr with
  | exhausted | short => contradiction
  | empty _ _ _ ih | retry _ _ _ _ _ ih => have := ih ok; omega
  | direct p _ => cases ok; exact ⟨by omega,p.room⟩
  | accept _ _ room _ => cases ok; exact ⟨by omega,room⟩

private theorem Pick.valid (p : Pick f s k j) (one : s.words = 1) :
    s.words ≤ ((cursor f k).skip (j*s.words)).left := by
  have := p.room
  simp only [Cursor.left,Cursor.skip,cursor,one,Nat.mul_one]
  omega

private theorem Pick.support (p : Pick f s k j) (one : s.words = 1) (v : Words64 3) :
    ((probe (cursor f k) s j).result v).1 ∈ μ.support := by
  have valid := p.valid one
  simp only [probe,valid,↓reduceIte]
  have sub : ∀ z, z ∈ ((trialLaw s.read).map Prod.fst).support → z ∈ μ.support := by
    rw [s.proj]
    exact fun _ => id
  apply sub
  rw [PMF.mem_support_map_iff]
  let w := ((cursor f k).skip (j*s.words)).take s.words
  refine ⟨(s.read w).result v,?_,rfl⟩
  rw [trialLaw,PMF.mem_support_bind_iff]
  refine ⟨w,PMF.mem_support_uniformOfFintype _,?_⟩
  rw [Request.law,PMF.mem_support_map_iff]
  exact ⟨v,PMF.mem_support_uniformOfFintype _,rfl⟩

theorem Trace.support {z : ℤ} {l : ℕ} (tr : Trace f s k o)
    (one : s.words = 1) (ok : o = some (z,l)) : some z ∈ μ.support := by
  induction tr with
  | exhausted | short => contradiction
  | empty _ _ _ ih | retry _ _ _ _ _ ih => exact ih ok
  | direct p req =>
    have hp := p.support one 0
    rw [req,Request.result] at hp
    cases ok
    exact hp
  | @accept k j g y p req room yes =>
    cases ok
    rw [← yes]
    have hp := p.support one ((cursor f (k+j+1)).take 3)
    rw [req,Request.result] at hp
    exact hp

private theorem Pick.run (p : Pick f s k j) (one : s.words = 1)
    (rest : ∀ z, Script ε m (next z)) :
    (cursor f k).run (.step s rest) =
      resume (probe (cursor f k) s j) (cursor f (k+j+1)) (more s rest) := by
  have hn := (winner_spec (cursor f k) s).2.1
  rw [p.index] at hn
  have valid := p.valid one
  rw [bypass _ _ rest j hn,run_step _ _ rest valid]
  simp only [probe,valid,↓reduceIte]
  have step : ((cursor f k).skip (j*s.words)).skip s.words = cursor f (k+j+1) := by
    simp only [one,Nat.mul_one]
    rfl
  rw [step]

/-- The trace may be substituted into any continuation of the script. -/
theorem Trace.run (tr : Trace f s k o) (one : s.words = 1)
    (rest : ∀ z, Script ε m (next z)) :
    (cursor f k).run (.step s rest) =
      o.bind (fun r => (cursor f r.2).run (rest r.1)) := by
  induction tr with
  | exhausted endPos =>
    exact Cursor.short _ _ _ (by simp only [Cursor.left,cursor,one]; omega)
  | @empty k o ok no _ ih =>
    have hn := (winner_spec (cursor f k) s).2.1
    rw [no] at hn
    rw [bypass _ _ rest 8 hn,one,Nat.mul_one]
    exact ih
  | direct p req => rw [p.run one rest,req]; rfl
  | short p req excess =>
    rw [p.run one rest,req,Lanes.resume,ite_eq_left (by simp only [Cursor.left,cursor]; omega)]
    rfl
  | accept p req room yes =>
    rw [p.run one rest,req,Lanes.resume,ite_eq_right (by simp only [Cursor.left,cursor]; omega),yes]
    rfl
  | retry p req room reject _ ih =>
    rw [p.run one rest,req,Lanes.resume,ite_eq_right (by simp only [Cursor.left,cursor]; omega),reject]
    exact ih

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
