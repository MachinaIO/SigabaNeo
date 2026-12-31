import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Run

/-!
# The host's continuation of an undecided proposal

`Sampler::sample_pre` in `cuda/sampler.cuh` reads `Proposal::status` after
`propose`, whose last launch is `decision_first`. While the word is `refine`
(5) and fewer than `max_refinements` (224) rounds have run, it calls
`refine_once(round+1)`, whose last launch is `decision_refill`, and reads the
word again. This file is the control flow of that loop against the compiled
launches.

* `poll` is the loop itself over the statuses read back. `poll_eq` combines
  per-round results for any sequence of decisions whose last one is final.
  It asks for a status only at a round the host reaches.
* `verdict` is `Gates.decisionAt` with the cutoff of round 224. `settle_rounds`
  identifies the first decided round with `Decision.rounds`, and
  `settle_check` with `Run.check 2 t p`.
* `first` and `round` are the two launches. They use `DecisionFirst.execute`
  and `Refill.execute` with `Refill.Model.sound` and `Refill.outcome_eq`,
  which are the memory part of `DecisionFirst.acceptImage` and of
  `Refill.correct`. No circuit register is mentioned.
* `refinement_status` identifies the last status with the reference decision.
* `offered`, `shortage` and `failed` state the result for a proposal tape of
  `Run.proposal`, including a sampler that ran out of words.

A CUDA error ends the host loop early and is outside this model.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request statusOf combined threadZero initialWord drawStatus)
open DecisionFirst.FP (code)

set_option exponentiation.threshold 1024

noncomputable section

/-! ## The loop of the host -/

/-- The status that `sample_pre` holds when its inner loop ends. `report k`
is the word read after `k` refinements, so `report 0` is the one left by
`propose`. The call `poll report 0 224` is the loop of `sampler.cuh`. -/
def poll (report : ℕ → ℕ) : ℕ → ℕ → ℕ
  | round, 0 => report round
  | round, fuel+1 => if report round = 5 then poll report (round+1) fuel else report round

/-- Any status other than `refine` ends the loop without a launch. This
includes `exhausted`, `invalid_target` and `invalid_bound`. -/
theorem poll_stop {report : ℕ → ℕ} {k : ℕ} (n : ℕ) (h : report k ≠ 5) :
    poll report k n = report k := by
  cases n with
  | zero => rfl
  | succ n => rw [poll,ite_eq_right h]

/-- The first decided entry of a sequence of decisions. -/
def settle (D : ℕ → Option Bool) : ℕ → ℕ → Bool
  | k, 0 => (D k).getD false
  | k, n+1 => (D k).getD (settle D (k+1) n)

theorem settle_congr {D E : ℕ → Option Bool} (n k : ℕ) (h : ∀ j, k ≤ j → D j = E j) :
    settle D k n = settle E k n := by
  induction n generalizing k with
  | zero => rw [settle,settle,h k le_rfl]
  | succ n ih => rw [settle,settle,h k le_rfl,ih (k+1) fun j hj => h j (by omega)]

theorem status_none : statusOf (code none) = 5 := rfl

theorem status_some (q : Bool) : statusOf (code (some q)) = if q then 0 else 4 := by
  cases q <;> rfl

/-- The device asks for a refinement exactly on an undecided comparison. -/
theorem status_refine (o : Option Bool) : statusOf (code o) = 5 ↔ o = none := by
  rcases o with _|_|_ <;> decide

/-- The status word after launch `k` for a sequence of decisions. -/
def status (D : ℕ → Option Bool) (k : ℕ) : ℕ := statusOf (code (D k))

/-- Combination of per-round results. Launch `j` has to report the status of
its decision only if every launch from `k` before it was undecided. The
decision at the cutoff must be final. -/
theorem poll_eq {D : ℕ → Option Bool} {report : ℕ → ℕ} (n k : ℕ) (last : D (k+n) ≠ none)
    (seen : ∀ j, k ≤ j → j ≤ k+n → (∀ i, k ≤ i → i < j → D i = none) →
      report j = statusOf (code (D j))) :
    poll report k n = statusOf (code (some (settle D k n))) := by
  induction n generalizing k with
  | zero =>
    have e := seen k le_rfl (by omega) (fun i _ _ => by omega)
    rw [poll,settle,e]
    cases h : D k with
    | none => exact (last h).elim
    | some q => rfl
  | succ n ih =>
    have e := seen k le_rfl (by omega) (fun i _ _ => by omega)
    rw [poll,settle,e]
    cases h : D k with
    | none =>
      rw [ite_eq_left status_none]
      refine ih (k+1) (by rwa [show k+1+n = k+(n+1) by omega]) fun j lo hi tie => ?_
      refine seen j (by omega) (by omega) fun i hi hj => ?_
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact h
      · exact tie i lt hj
    | some q =>
      rw [ite_eq_right (by cases q <;> decide)]
      rfl

/-- The loop ends with `ok` or `retry`. It never returns `refine`. -/
theorem poll_final {D : ℕ → Option Bool} {report : ℕ → ℕ} (n k : ℕ) (last : D (k+n) ≠ none)
    (seen : ∀ j, k ≤ j → j ≤ k+n → (∀ i, k ≤ i → i < j → D i = none) →
      report j = statusOf (code (D j))) :
    poll report k n = if settle D k n then 0 else 4 :=
  (poll_eq n k last seen).trans (status_some _)

/-! ## The decisions of the device -/

variable {bd : ℕ → Decision.Bounds} {c : ComparisonCoin}

/-- The decision of round `k`. Round 224 has no continuation. -/
def verdict (bd : ℕ → Decision.Bounds) (c : ComparisonCoin) (k : ℕ) : Option Bool :=
  Gates.decisionAt k (decide (k = 224)) (bd k) c

/-- The cutoff: round 224 always decides. -/
theorem verdict_last : verdict bd c 224 ≠ none := by
  unfold verdict Gates.decisionAt
  cases Double.PTX.quick (bd 224) (highBits c) with
  | some q => exact Option.some_ne_none q
  | none => simp [Gates.audited]

/-- The first decided round up to the cutoff is the bounded test. -/
theorem settle_rounds (bd : ℕ → Decision.Bounds) (c : ComparisonCoin) (n k : ℕ)
    (hk : k+n = 224) : settle (verdict bd c) k n = Decision.rounds bd c k n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 224 := by omega
    rw [settle,Decision.rounds,verdict,Gates.decisionAt]
    cases Double.PTX.quick (bd 224) (highBits c) with
    | some q => rfl
    | none => simp [Gates.audited]
  | succ n ih =>
    have ne : k ≠ 224 := by omega
    rw [settle,Decision.rounds,ih (k+1) (by omega),verdict,Gates.decisionAt,decide_eq_false ne]
    cases Double.PTX.quick (bd k) (highBits c) with
    | some q => rfl
    | none =>
      simp only [Gates.audited,Bool.false_eq_true,↓reduceIte,Option.getD_none]
      by_cases h0 : k = 0
      · simp [h0]
      · by_cases hi : c.val < Fixed.cutoff (bd k).hi 0
        · simp [h0,hi]
        · by_cases lo : Fixed.cutoff (bd k).lo 0 ≤ c.val <;> simp [h0,hi,lo]

/-- The first launch has its own saturation test. Later launches use `later`. -/
def decisions (first : Option Bool) (later : ℕ → Option Bool) : ℕ → Option Bool
  | 0 => first
  | k+1 => later (k+1)

variable {w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
variable {key draw work coins : Buffer} {heap : List Alloc}
variable {f : DecisionFirst.Data} {a : Request}

/-- The decisions of `decision_first` and of every `decision_refill` round on
one proposal: the actual first answer and the interval comparisons. -/
def answers (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (f : DecisionFirst.Data)
    (a : Request) : ℕ → Option Bool :=
  decisions (f.answer a)
    (verdict (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) a.coin)

theorem answers_last {b : ℕ} : answers b t p f a 224 ≠ none := verdict_last

/-- The first decided launch is the correction test of `Run`. -/
theorem settle_check (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) :
    settle (answers 2 t p f a) 0 224 = Run.check 2 t p a.coin := by
  rw [Run.check_eq gen p,Accumulator.accept_eq gen hp a.coin,
    DecisionFirst.continue_eq gen hp ht hr,
    ← settle_rounds (Decision.interval (flatFin (rowX t)) (Decision.shift 2) p) a.coin 223 1 rfl]
  change (f.answer a).getD (settle (answers 2 t p f a) 1 223) = _
  rw [settle_congr 223 1 fun j hj => ?_]
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  rfl

/-! ## The two launches -/

/-- The status, and on a tie the workspace, left by `decision_first` for a
live proposal. Only the squared norm of the image is assumed of the partials. -/
theorem first (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (h : DecisionFirst.Prepared key draw work coins heap f a) (ok : a.status = 0)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2) :
    DecisionFirst.Reply key draw work coins heap f a := by
  have hd := DecisionFirst.squares_nonneg ht
  obtain ⟨z,out⟩ := DecisionFirst.execute h ok hd (DecisionFirst.squares_lt gen hp ht)
  refine ⟨_,decision_first_ptx_decoded,z,out.finished,?_,DecisionFirst.resume h hd out,
    DecisionFirst.untouched out⟩
  have eq := DecisionFirst.reply out
  unfold DecisionFirst.Data.reply at eq
  exact DecisionFirst.resultStatus eq

/-- A proposal that already failed keeps its status through `decision_first`. -/
theorem failed (h : DecisionFirst.Prepared key draw work coins heap f a)
    (fail : a.status ≠ 0) (hd : 0 ≤ f.total) (hb : f.total < 2^127) :
    ∃ z, Result (DecisionFirst.machine key draw work coins heap) z ∧
      draw.initialized z.mem 4 drawStatus a.status := by
  obtain ⟨z,done,same⟩ := DecisionFirst.skipped h fail hd hb
  exact ⟨z,done,Refill.moved (fun l e => same l (DecisionFirst.stable_field l e)) h.current⟩

/-- One `decision_refill` launch from its raw input, the invariant of the
saved words and the tile sums of the dot launch. Every schedule writes the
status of the interval comparison of round `k`. -/
theorem round {b : ℕ} (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    {k : ℕ} {g : Refill.Data} (m : Refill.Model b t p k g a)
    (h : Refill.Input b w key draw work k heap g a) (ok : a.status = 5)
    (parts : Refill.Partials b t p k g) :
    Refill.outcome b k (g.acc 11) g a =
      verdict (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) a.coin k ∧
    Maximum.Executes (Refill.machine b w key draw work k heap)
      (combined (Refill.updated b w draw work k (g.acc 11) g a) threadZero)
      (fun y => Refill.Reply b w draw work k a (g.acc 11) (Refill.span g a)
        (Refill.outcome b k (g.acc 11) g a) (Refill.machine b w key draw work k heap).init
        y.mem) := by
  obtain ⟨-,-,bd,lim⟩ := m.sound gen hp h parts
  refine ⟨?_,Refill.execute h ok lim⟩
  rw [verdict,← bd]
  exact Refill.outcome_eq h.round.1

/-! ## The saved words along the loop -/

/-- The request seen by the refinement launches: the same row bound and coin
under the status `refine`. -/
def refining (a : Request) : Request := ⟨5,a.row,a.tape⟩

/-- The leading Q32.224 word of the accumulator `v 2^(208-s)` before the
first refinement, for the shift `s` of the base. It drops `64+s` low bits. -/
def leadWord (b : ℕ) (v : ℤ) := v.toNat * 2^(144-2*Decision.shift b)

theorem leadWord_two (v : ℤ) : leadWord 2 v = initialWord v := rfl

/-- The data read by round `j+1`. Round one reads the accumulator
`v 2^(208-s)` and the tail saved by `decision_first`. A later round reads
what the round before it saved. The partials are always the tile sums of
the dot launch. -/
def frame (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request) :
    ℕ → Refill.Data
  | 0 => ⟨v.toNat*2^(208-Decision.shift b),tailWord (leadWord b v) a.row 0,
      Refill.dotParts b t p 1⟩
  | j+1 => ⟨(frame b t p v a j).acc 11,Refill.span (frame b t p v a j) a,
      Refill.dotParts b t p (j+2)⟩

theorem frame_parts {b : ℕ} (v : ℤ) (a : Request) (j : ℕ) :
    Refill.Partials b t p (j+1) (frame b t p v a j) := by
  cases j <;> exact Refill.partials_dot _ _

/-- The buffers and heap of one refinement launch. -/
structure Site where
  key : Buffer
  draw : Buffer
  work : Buffer
  heap : List Alloc

/-- An undecided first answer passed the saturation test. -/
theorem first_small (tie : f.answer a = none) : initialWord f.total < 64 * 2^224 := by
  unfold DecisionFirst.Data.answer at tie
  by_contra big
  rw [ite_eq_right (by rwa [show (2:ℕ)^230 = 64 * 2^224 by decide])] at tie
  exact Option.some_ne_none _ tie

/-- The loop over the status words that the launches write. -/
theorem refinement_status (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) :
    poll (status (answers 2 t p f a)) 0 224 = if Run.check 2 t p a.coin then 0 else 4 := by
  rw [← settle_check gen hp ht hr]
  exact poll_final 224 0 answers_last fun _ _ _ _ => rfl

/-! ## Proposal tapes -/

variable {r : Run.Proposal 2 w}

/-- A proposal read from a tape satisfies the bound used above. -/
theorem white_bound (gen : Generated 2 pub t) (white : Run.white gen r.1 = some p) (i) :
    |(p i : ℝ)| ≤ 8*S 2 := by
  have hp : some p ∈ (whiteLaw w gen.base).support := by
    rw [← Run.white_law gen,PMF.mem_support_map_iff]
    exact ⟨r.1,PMF.mem_support_uniformOfFintype _,white⟩
  exact whiteLaw_bound hp i

/-- A sampler that ran out of words is a final failure. The host then holds a
status other than `refine` and `poll_stop` applies. -/
theorem shortage (gen : Generated 2 pub t) (white : Run.white gen r.1 = none) :
    Run.proposal gen r = some none := by
  unfold Run.proposal Run.proposalWith
  rw [white]

/-- Success and rejection of `Run.proposal` on the tape of a live proposal
are the statuses `ok` and `retry` at the end of the host loop. The request
carries the three comparison words of that tape. -/
theorem offered (gen : Generated 2 pub t) (white : Run.white gen r.1 = some p)
    (tape : a.tape = triple r.2) (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) :
    let flag := poll (status (answers 2 t p f a)) 0 224
    (Run.proposal gen r = some (some p) ∧ flag = 0) ∨
    (Run.proposal gen r = none ∧ flag = 4) := by
  dsimp only
  have run := refinement_status gen (white_bound gen white) ht hr
  have coin : a.coin = coin3 (triple r.2) := by
    unfold Request.coin
    rw [tape]
  have value : Run.proposal gen r =
      if Run.check 2 t p a.coin then some (some p) else none := by
    unfold Run.proposal Run.proposalWith
    rw [white,coin]
  rw [run,value]
  by_cases acc : Run.check 2 t p a.coin = true
  · exact .inl ⟨ite_eq_left acc,ite_eq_left acc⟩
  · exact .inr ⟨ite_eq_right acc,ite_eq_right acc⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
