import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteRound

/-!
# The pure trace of one white warp

A warp runs at most 24 ballots. `Round.Trace` lists the four ways in which a ballot ends
or continues the loop, together with the output coordinates that are fixed at that
point. `Round.trace` states that the trace from the first ballot agrees with
`Geometric.readWhite` on the row of the shared tape.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

set_option maxRecDepth 8192

namespace Round

variable {p : Entry.Params}

/-- The values of this ballot occupy the output from `a.made` on, up to the capacity. -/
def Matches (a : Round p) (out : ℕ → ℤ) : Prop :=
  ∀ j (h : j < a.values.length), a.made+j < 128 → out (a.made+j) = a.values[j]

/-- The ballots from `a` on end with the failure flag `bad` and the output `out`. -/
inductive Trace : Round p → Bool → (ℕ → ℤ) → Prop
  /-- The ballot needs more triples than the reserve holds. -/
  | over {a : Round p} {out : ℕ → ℤ} (cap : 24 < a.spent)
      (zero : ∀ i, a.made ≤ i → i < 128 → out i = 0) : Trace a true out
  /-- The ballot fills the output. -/
  | full {a : Round p} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (done : 128 ≤ a.count)
      (values : a.Matches out) : Trace a false out
  /-- The last ballot leaves the output short. -/
  | last {a : Round p} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (short : a.count < 128)
      (stop : 24 ≤ a.index+1) (values : a.Matches out)
      (zero : ∀ i, a.count ≤ i → i < 128 → out i = 0) : Trace a true out
  /-- The loop continues with the next ballot. -/
  | more {a : Round p} {bad : Bool} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (short : a.count < 128)
      (iter : a.index+1 < 24) (values : a.Matches out) (rest : Trace a.next bad out) :
      Trace a bad out

/-- The output that keeps `pre` below `a.made` and then lists the values of the ballot. -/
private noncomputable def fill (a : Round p) (pre : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < a.made then pre i else a.values.getD (i-a.made) 0

private theorem fill_below (a : Round p) (pre : ℕ → ℤ) {i : ℕ} (h : i < a.made) :
    a.fill pre i = pre i := by
  rw [fill,ite_eq_left h]

private theorem fill_value (a : Round p) (pre : ℕ → ℤ) {j : ℕ} (h : j < a.values.length) :
    a.fill pre (a.made+j) = a.values[j] := by
  rw [fill,ite_eq_right (by omega),Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ h]

private theorem fill_zero (a : Round p) (pre : ℕ → ℤ) {i : ℕ} (h : a.count ≤ i) :
    a.fill pre i = 0 := by
  unfold count at h
  rw [fill,ite_eq_right (by omega)]
  exact List.getD_eq_default _ _ (by omega)

private theorem one (hb : 2 ≤ p.base) {k : ℕ} (a : Round p)
    (t d : ℕ) (pos : 0 < k) {α : Type} (g : ZV k → α) :
    Batch.feed hb a.cand a.extra (d*32+32) k t g =
      if t < Batch.need a.requests then none
      else Batch.feed hb (fun i => a.cand (32+i))
        (fun i => a.extra (Batch.need a.requests+i)) (d*32) (k-a.values.length)
        (t-Batch.need a.requests) fun rest => g (Batch.prepend a.values rest) :=
  Batch.feed_ballot (hb := hb) (r := a.requests) (w := a.cand)
    (u := a.extra) (t := t) (n := d*32)
    (fun i _ => a.read hb i) pos (Nat.mul_mod_left _ _) g

private theorem done (hb : 2 ≤ p.base) {α : Type} {k t n : ℕ}
    {w : ℕ → Words64 (stepWords (whiteHalf p.base))}
    {u : ℕ → Words64 3} (hk : k = 0) (hn : n % 32 = 0) (g : ZV k → α) (y : ZV k) :
    Batch.feed hb w u n k t g = some (g y) := by
  subst hk
  rw [Batch.feed_full hn]
  exact congrArg (fun z => some (g z)) (funext fun i => i.elim0)

private theorem stuck (hb : 2 ≤ p.base) {α : Type} {k t : ℕ}
    {w : ℕ → Words64 (stepWords (whiteHalf p.base))}
    {u : ℕ → Words64 3} (hk : 0 < k) (g : ZV k → α) :
    Batch.feed hb w u 0 k t g = none := by
  rw [Batch.feed_zero,ite_eq_right (by omega)]

/-- The remaining `d` ballots of a warp agree with a trace that extends `pre`. -/
private theorem run (hb : 2 ≤ p.base) :
    ∀ (d : ℕ) (a : Round p) (k t : ℕ), d + a.index = 24 → k + a.made = 128 →
    t + a.used = 24 → 0 < d → 0 < k → ∀ pre : ℕ → ℤ, ∃ bad out, Trace a bad out ∧
      (∀ i < a.made, out i = pre i) ∧ ∀ {α : Type} (g : ZV k → α),
        Batch.feed hb a.cand a.extra (d*32) k t g =
          if bad then none else some (g fun i => out (a.made+i.val)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ h; exact absurd h (lt_irrefl _)
  | succ d ih =>
    intro a k t hd hk ht _ pos pre
    have step : ∀ {α : Type} (g : ZV k → α),
        Batch.feed hb a.cand a.extra ((d+1)*32) k t g =
          if t < Batch.need a.requests then none
          else Batch.feed hb (fun i => a.cand (32+i))
            (fun i => a.extra (Batch.need a.requests + i)) (d*32) (k - a.values.length)
            (t - Batch.need a.requests) fun rest => g (Batch.prepend a.values rest) := by
      intro α g
      rw [Nat.succ_mul]
      exact one hb a t d pos g
    have spent : a.spent = a.used + Batch.need a.requests := rfl
    have count : a.count = a.made + a.values.length := rfl
    by_cases cap : 24 < a.spent
    · refine ⟨true,fun i => if i < a.made then pre i else 0,
        .over cap fun i h _ => ite_eq_right (by omega),fun i h => ite_eq_left h,fun g => ?_⟩
      rw [step,ite_eq_left (by omega)]
      rfl
    have fit : a.spent ≤ 24 := Nat.le_of_not_lt cap
    have values : a.Matches (a.fill pre) := fun j h _ => a.fill_value pre h
    have glue : ∀ {out : ℕ → ℤ} (rest : ZV (k - a.values.length)), a.Matches out →
        (∀ i : Fin (k - a.values.length), rest i = out (a.count+i.val)) →
        Batch.prepend a.values rest = fun i : Fin k => out (a.made+i.val) := by
      intro out rest hm hr
      funext i
      unfold Batch.prepend
      split
      · next h => exact (hm _ h (by omega)).symm
      · next h =>
        rw [hr,count]
        congr 1
        change a.made + a.values.length + (i.val - a.values.length) = a.made + i.val
        omega
    by_cases short : a.count < 128
    · by_cases iter : a.index+1 < 24
      · have same : ∀ i < a.made, a.fill pre i = pre i := fun i h => a.fill_below pre h
        obtain ⟨bad,out,tr,old,eq⟩ := ih a.next (k - a.values.length)
          (t - Batch.need a.requests)
          (by change d + (a.index+1) = 24; omega)
          (by change k - a.values.length + a.count = 128; omega)
          (by change t - Batch.need a.requests + a.spent = 24; omega)
          (by change a.index+1 < 24 at iter; omega) (by omega) (a.fill pre)
        have hm : a.Matches out := fun j h lt =>
          (old _ (by change a.made + j < a.count; omega)).trans (a.fill_value pre h)
        refine ⟨bad,out,.more fit short iter hm tr,fun i h =>
          (old i (by change i < a.count; omega)).trans (same i h),fun g => ?_⟩
        have hw : (fun i => a.cand (32+i)) = a.next.cand :=
          funext fun i => (a.cand_next i).symm
        have hu : (fun i => a.extra (Batch.need a.requests + i)) = a.next.extra := by
          funext i
          change suffix p.shift a.tape a.row (a.used + (Batch.need a.requests + i)) =
            suffix p.shift a.tape a.row (a.spent + i)
          rw [spent,Nat.add_assoc]
        rw [step,ite_eq_right (by omega),hw,hu,eq]
        cases bad with
        | true => rfl
        | false =>
          exact congrArg (fun z => some (g z)) (glue _ hm fun _ => rfl)
      · refine ⟨true,a.fill pre,
          .last fit short (by omega) values fun i h _ => a.fill_zero pre h,
          fun i h => a.fill_below pre h,fun g => ?_⟩
        have d0 : d = 0 := by omega
        subst d0
        rw [step,ite_eq_right (by omega),Nat.zero_mul,stuck hb (by omega)]
        rfl
    · refine ⟨false,a.fill pre,.full fit (by omega) values,
        fun i h => a.fill_below pre h,fun g => ?_⟩
      rw [step,ite_eq_right (by omega),
        done hb (by omega) (Nat.mul_mod_left _ _) _ (fun i => a.fill pre (a.count+i.val)),
        glue _ values fun _ => rfl]
      rfl

/-- The trace of a warp from its first ballot agrees with the white reader on the row. -/
theorem trace (hb : 2 ≤ p.base) (f : Tape) (k : Fin ((136+p.width)*8)) : ∃ bad out,
    Trace (p := p) ⟨f,k.val,0,0,0⟩ bad out ∧
    Geometric.readWhite hb (tapes p.base p.width f k) =
      if bad then none else some (fun i => out i.val) := by
  obtain ⟨bad,out,tr,_,eq⟩ := run hb 24 (⟨f,k.val,0,0,0⟩ : Round p) 128 24 rfl rfl rfl
    (by decide) (by decide) (fun _ => 0)
  refine ⟨bad,out,tr,?_⟩
  have tape : tapes p.base p.width f k =
      ((fun i : Fin 768 => (⟨f,k.val,0,0,0⟩ : Round p).cand i.val,
        fun i : Fin 24 => (⟨f,k.val,0,0,0⟩ : Round p).extra i.val) :
        Geometric.WhiteTape p.base) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [proposal_at hb]
      change proposal p.base f k.val i.val = proposal p.base f k.val (0*32+i.val)
      rw [Nat.zero_mul,Nat.zero_add]
    · rw [suffix_at hb]
      change suffix _ f k.val i.val = suffix _ f k.val (0+i.val)
      rw [Nat.zero_add]
      rfl
  rw [tape]
  have key := eq (α := ZV 128) id
  simp only [Nat.zero_add,id] at key
  exact key

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
