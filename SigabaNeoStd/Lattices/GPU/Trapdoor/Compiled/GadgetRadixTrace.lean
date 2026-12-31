import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lanes

/-!
# One scalar draw of `GadgetStream::sample` for any step and tape length

The loop in `cuda/gaussian.cuh` runs while a whole prefix of `step` words
fits below `gadget_words`. Eight lanes inspect consecutive prefixes. A
lane whose prefix does not fit casts no vote. The earliest vote moves
the cursor past its own prefix. A tie then reserves three more words, or
ends the stream if they do not fit. A rejected tie starts a new ballot
at the advanced cursor.

Here `step` is the word count of the slot and `stop` is the tape length.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Stream
open scoped ENNReal
open Lanes

noncomputable section

variable {α : Type} {m n stop : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)}
    {next : ℤ → Plan α n} {f : Tape} {s : Stream.Slot ε m μ}

/-- Position `k` on a tape of `stop` words. -/
def cursor (f : Tape) (stop k : ℕ) : Cursor := ⟨stop,k,f⟩

theorem cursor_take (f : Tape) (stop k c : ℕ) (i : Fin c) :
    (cursor f stop k).take c i = f (k+i.val) := rfl

/-- The request seen by lane `j` of the ballot at position `k`. -/
abbrev request (f : Tape) (stop : ℕ) (s : Stream.Slot ε m μ) (k j : ℕ) : Request :=
  probe (cursor f stop k) s j

theorem request_fit {k j : ℕ} (fit : k+(j+1)*s.words ≤ stop) :
    request f stop s k j = s.read ((cursor f stop (k+j*s.words)).take s.words) := by
  have valid : s.words ≤ ((cursor f stop k).skip (j*s.words)).left := by
    rw [Nat.succ_mul] at fit
    simp only [Cursor.left,Cursor.skip,cursor]
    omega
  simp only [request,probe,valid,↓reduceIte]
  rfl

/-- A lane without a complete prefix reads zero words and votes no. -/
theorem request_short {k j : ℕ} (short : stop < k+(j+1)*s.words) :
    request f stop s k j = .now none := by
  have bad : ¬s.words ≤ ((cursor f stop k).skip (j*s.words)).left := by
    have := s.positive
    rw [Nat.succ_mul] at short
    simp only [Cursor.left,Cursor.skip,cursor]
    omega
  simp only [request,probe,bad,↓reduceIte]

private theorem lane_le (s : Stream.Slot ε m μ) (j : ℕ) : s.words ≤ (j+1)*s.words :=
  Nat.le_mul_of_pos_left s.words (Nat.succ_pos j)

/-- The winning lane holds a complete prefix, even in a partial ballot. -/
structure Pick (f : Tape) (stop : ℕ) (s : Stream.Slot ε m μ) (k j : ℕ) : Prop where
  index : winner (cursor f stop k) s = j
  lane : j < 8
  room : k+(j+1)*s.words ≤ stop

/-- A trace returns the sample and the position of the next unread word.
After eight silent lanes the position may pass the end of the tape. -/
inductive Draw (f : Tape) (stop : ℕ) (s : Stream.Slot ε m μ) :
    ℕ → Option (ℤ × ℕ) → Prop
  | exhausted {k} (endPos : stop < k+s.words) : Draw f stop s k none
  | empty {k o} (ok : k+s.words ≤ stop) (no : winner (cursor f stop k) s = 8)
      (rest : Draw f stop s (k+8*s.words) o) : Draw f stop s k o
  | direct {k j z} (p : Pick f stop s k j) (req : request f stop s k j = .now (some z)) :
      Draw f stop s k (some (z,k+(j+1)*s.words))
  | short {k j g} (p : Pick f stop s k j) (req : request f stop s k j = .tie g)
      (excess : stop < k+(j+1)*s.words+3) : Draw f stop s k none
  | accept {k j g z} (p : Pick f stop s k j) (req : request f stop s k j = .tie g)
      (room : k+(j+1)*s.words+3 ≤ stop)
      (yes : g ((cursor f stop (k+(j+1)*s.words)).take 3) = some z) :
      Draw f stop s k (some (z,k+(j+1)*s.words+3))
  | retry {k j g o} (p : Pick f stop s k j) (req : request f stop s k j = .tie g)
      (room : k+(j+1)*s.words+3 ≤ stop)
      (reject : g ((cursor f stop (k+(j+1)*s.words)).take 3) = none)
      (rest : Draw f stop s (k+(j+1)*s.words+3) o) : Draw f stop s k o

/-- The loop ends on every tape. -/
theorem draw (f : Tape) (stop : ℕ) (s : Stream.Slot ε m μ) (k : ℕ) :
    ∃ o, Draw f stop s k o := by
  have hw := s.positive
  by_cases endPos : stop < k+s.words
  · exact ⟨_,.exhausted endPos⟩
  obtain ⟨bound,_,hit⟩ := winner_spec (cursor f stop k) s
  generalize e : winner (cursor f stop k) s = j at bound hit
  by_cases no : j = 8
  · obtain ⟨o,rest⟩ := draw f stop s (k+8*s.words)
    exact ⟨o,.empty (by omega) (e.trans no) rest⟩
  have hj : j < 8 := by omega
  have vote := hit hj
  have room : k+(j+1)*s.words ≤ stop := by
    by_contra miss
    have none := request_short (f := f) (s := s) (not_le.mp miss)
    rw [request] at none
    rw [none] at vote
    contradiction
  have p : Pick f stop s k j := ⟨e,hj,room⟩
  cases req : request f stop s k j with
  | now v =>
    cases v with
    | none =>
      rw [request] at req
      rw [req] at vote
      contradiction
    | some z => exact ⟨_,.direct p req⟩
  | tie g =>
    by_cases fit : k+(j+1)*s.words+3 ≤ stop
    · cases answer : g ((cursor f stop (k+(j+1)*s.words)).take 3) with
      | none =>
        obtain ⟨o,rest⟩ := draw f stop s (k+(j+1)*s.words+3)
        exact ⟨o,.retry p req fit answer rest⟩
      | some z => exact ⟨_,.accept p req fit answer⟩
    · exact ⟨_,.short p req (by omega)⟩
termination_by stop - k
decreasing_by all_goals omega

variable {o : Option (ℤ × ℕ)} {k j : ℕ}

/-- Every earlier lane of the winning ballot is silent. -/
theorem Pick.silent (p : Pick f stop s k j) {i : ℕ} (hi : i < j) :
    request f stop s k i = .now none := by
  have h := (winner_spec (cursor f stop k) s).2.1
  rw [p.index] at h
  exact inactive.mp (h i hi)

theorem Pick.vote (p : Pick f stop s k j) : active (request f stop s k j) = true := by
  have h := (winner_spec (cursor f stop k) s).2.2
  rw [p.index] at h
  exact h p.lane

/-- The winning request is a function of the words of its own prefix. -/
theorem Pick.read (p : Pick f stop s k j) :
    request f stop s k j = s.read ((cursor f stop (k+j*s.words)).take s.words) :=
  request_fit p.room

/-- The words of the winning prefix lie on the tape. -/
theorem Pick.inside (p : Pick f stop s k j) {i : ℕ} (hi : i < s.words) :
    k+j*s.words+i < stop := by
  have := p.room
  rw [Nat.succ_mul] at this
  omega

theorem Draw.position {z : ℤ} {l : ℕ} (tr : Draw f stop s k o)
    (ok : o = some (z,l)) : k < l ∧ l ≤ stop := by
  have hw := s.positive
  induction tr with
  | exhausted | short => contradiction
  | empty _ _ _ ih | retry _ _ _ _ _ ih => have := ih ok; omega
  | @direct k j _ p _ =>
    cases ok
    have := lane_le s j
    exact ⟨by omega,p.room⟩
  | accept _ _ room _ => cases ok; exact ⟨by omega,room⟩

private theorem Pick.valid (p : Pick f stop s k j) :
    s.words ≤ ((cursor f stop k).skip (j*s.words)).left := by
  have := p.room
  rw [Nat.succ_mul] at this
  simp only [Cursor.left,Cursor.skip,cursor]
  omega

private theorem Pick.support (p : Pick f stop s k j) (v : Words64 3) :
    ((request f stop s k j).result v).1 ∈ μ.support := by
  have valid := p.valid
  simp only [request,probe,valid,↓reduceIte]
  have sub : ∀ z, z ∈ ((trialLaw s.read).map Prod.fst).support → z ∈ μ.support := by
    rw [s.proj]
    exact fun _ => id
  apply sub
  rw [PMF.mem_support_map_iff]
  let w := ((cursor f stop k).skip (j*s.words)).take s.words
  refine ⟨(s.read w).result v,?_,rfl⟩
  rw [trialLaw,PMF.mem_support_bind_iff]
  refine ⟨w,PMF.mem_support_uniformOfFintype _,?_⟩
  rw [Request.law,PMF.mem_support_map_iff]
  exact ⟨v,PMF.mem_support_uniformOfFintype _,rfl⟩

/-- A returned integer lies in the support of the scalar trial. -/
theorem Draw.support {z : ℤ} {l : ℕ} (tr : Draw f stop s k o)
    (ok : o = some (z,l)) : some z ∈ μ.support := by
  induction tr with
  | exhausted | short => contradiction
  | empty _ _ _ ih | retry _ _ _ _ _ ih => exact ih ok
  | direct p req =>
    have hp := p.support 0
    rw [req,Request.result] at hp
    cases ok
    exact hp
  | @accept k j g y p req room yes =>
    cases ok
    rw [← yes]
    have hp := p.support ((cursor f stop (k+(j+1)*s.words)).take 3)
    rw [req,Request.result] at hp
    exact hp

private theorem Pick.run (p : Pick f stop s k j) (rest : ∀ z, Script ε m (next z)) :
    (cursor f stop k).run (.step s rest) =
      resume (request f stop s k j) (cursor f stop (k+(j+1)*s.words)) (more s rest) := by
  have hn := (winner_spec (cursor f stop k) s).2.1
  rw [p.index] at hn
  have valid := p.valid
  rw [bypass _ _ rest j hn,run_step _ _ rest valid]
  simp only [request,probe,valid,↓reduceIte]
  have step : ((cursor f stop k).skip (j*s.words)).skip s.words =
      cursor f stop (k+(j+1)*s.words) := by
    simp only [Cursor.skip,cursor,Nat.succ_mul,Nat.add_assoc]
  rw [step]

/-- The trace may be substituted into any continuation of the script. -/
theorem Draw.run (tr : Draw f stop s k o) (rest : ∀ z, Script ε m (next z)) :
    (cursor f stop k).run (.step s rest) =
      o.bind (fun r => (cursor f stop r.2).run (rest r.1)) := by
  have hw := s.positive
  induction tr with
  | exhausted endPos =>
    exact Cursor.short _ _ _ (by simp only [Cursor.left,cursor]; omega)
  | @empty k o ok no _ ih =>
    have hn := (winner_spec (cursor f stop k) s).2.1
    rw [no] at hn
    rw [bypass _ _ rest 8 hn]
    exact ih
  | direct p req => rw [p.run rest,req]; rfl
  | short p req excess =>
    rw [p.run rest,req,Lanes.resume,ite_eq_left (by simp only [Cursor.left,cursor]; omega)]
    rfl
  | accept p req room yes =>
    rw [p.run rest,req,Lanes.resume,ite_eq_right (by simp only [Cursor.left,cursor]; omega),yes]
    rfl
  | retry p req room reject _ ih =>
    rw [p.run rest,req,Lanes.resume,ite_eq_right (by simp only [Cursor.left,cursor]; omega),reject]
    exact ih

/-- The loop is deterministic. -/
theorem Draw.unique {o' : Option (ℤ × ℕ)} (a : Draw f stop s k o) (b : Draw f stop s k o') :
    o = o' := by
  induction a with
  | exhausted endPos =>
    cases b with
    | exhausted => rfl
    | empty ok => omega
    | direct p | short p | accept p | retry p =>
      have := p.room
      have := lane_le s ‹ℕ›
      omega
  | empty ok no _ ih =>
    cases b with
    | exhausted => omega
    | empty _ _ rest => exact ih rest
    | direct p | short p | accept p | retry p =>
      have := p.index
      have := p.lane
      omega
  | direct p req =>
    cases b with
    | exhausted =>
      have := p.room
      have := lane_le s ‹ℕ›
      omega
    | empty _ no =>
      have := p.index
      have := p.lane
      omega
    | direct p' req' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
      rfl
    | short p' req' | accept p' req' | retry p' req' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
  | short p req excess =>
    cases b with
    | exhausted => rfl
    | empty _ no =>
      have := p.index
      have := p.lane
      omega
    | short => rfl
    | direct p' req' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
    | accept p' _ room | retry p' _ room =>
      obtain rfl := p.index.symm.trans p'.index
      omega
  | accept p req room yes =>
    cases b with
    | exhausted =>
      have := p.room
      have := lane_le s ‹ℕ›
      omega
    | empty _ no =>
      have := p.index
      have := p.lane
      omega
    | direct p' req' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
    | short p' _ excess =>
      obtain rfl := p.index.symm.trans p'.index
      omega
    | accept p' req' _ yes' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
      cases yes.symm.trans yes'
      rfl
    | retry p' req' _ reject' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
      cases yes.symm.trans reject'
  | retry p req room reject _ ih =>
    cases b with
    | exhausted =>
      have := p.room
      have := lane_le s ‹ℕ›
      omega
    | empty _ no =>
      have := p.index
      have := p.lane
      omega
    | direct p' req' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
    | short p' _ excess =>
      obtain rfl := p.index.symm.trans p'.index
      omega
    | accept p' req' _ yes' =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
      cases reject.symm.trans yes'
    | retry p' req' _ _ rest =>
      obtain rfl := p.index.symm.trans p'.index
      cases req.symm.trans req'
      exact ih rest

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace
