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

/-- The values of this ballot occupy the output from `a.made` on, up to the capacity. -/
def Matches (a : Round) (out : ℕ → ℤ) : Prop :=
  ∀ j (h : j < a.values.length), a.made+j < 128 → out (a.made+j) = a.values[j]

/-- The ballots from `a` on end with the failure flag `bad` and the output `out`. -/
inductive Trace : Round → Bool → (ℕ → ℤ) → Prop
  /-- The ballot needs more triples than the reserve holds. -/
  | over {a : Round} {out : ℕ → ℤ} (cap : 24 < a.spent)
      (zero : ∀ i, a.made ≤ i → i < 128 → out i = 0) : Trace a true out
  /-- The ballot fills the output. -/
  | full {a : Round} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (done : 128 ≤ a.count)
      (values : a.Matches out) : Trace a false out
  /-- The last ballot leaves the output short. -/
  | last {a : Round} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (short : a.count < 128)
      (stop : 24 ≤ a.index+1) (values : a.Matches out)
      (zero : ∀ i, a.count ≤ i → i < 128 → out i = 0) : Trace a true out
  /-- The loop continues with the next ballot. -/
  | more {a : Round} {bad : Bool} {out : ℕ → ℤ} (fit : a.spent ≤ 24) (short : a.count < 128)
      (iter : a.index+1 < 24) (values : a.Matches out) (rest : Trace a.next bad out) :
      Trace a bad out

private theorem hb : 2 ≤ 2 := le_rfl

/-- The output that keeps `pre` below `a.made` and then lists the values of the ballot. -/
private noncomputable def fill (a : Round) (pre : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < a.made then pre i else a.values.getD (i-a.made) 0

private theorem fill_below (a : Round) (pre : ℕ → ℤ) {i : ℕ} (h : i < a.made) :
    a.fill pre i = pre i := by
  rw [fill,ite_eq_left h]

private theorem fill_value (a : Round) (pre : ℕ → ℤ) {j : ℕ} (h : j < a.values.length) :
    a.fill pre (a.made+j) = a.values[j] := by
  rw [fill,ite_eq_right (by omega),Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ h]

private theorem fill_zero (a : Round) (pre : ℕ → ℤ) {i : ℕ} (h : a.count ≤ i) :
    a.fill pre i = 0 := by
  unfold count at h
  rw [fill,ite_eq_right (by omega)]
  exact List.getD_eq_default _ _ (by omega)

private theorem one {b k : ℕ} (base : 2 ≤ b) (half : whiteHalf b = 2^21) (a : Round)
    (t d : ℕ) (pos : 0 < k) {α : Type} (g : ZV k → α) :
    Batch.feed base (fun i _ => a.word i) a.extra (d*32+32) k t g =
      if t < Batch.need a.requests then none
      else Batch.feed base (fun i _ => a.word (32+i))
        (fun i => a.extra (Batch.need a.requests+i)) (d*32) (k-a.values.length)
        (t-Batch.need a.requests) fun rest => g (Batch.prepend a.values rest) :=
  Batch.feed_ballot (hb := base) (r := a.requests) (w := fun i _ => a.word i)
    (u := a.extra) (t := t) (n := d*32)
    (fun i _ => a.read base half i) pos (Nat.mul_mod_left _ _) g

private theorem done {α : Type} {k t n : ℕ} {w : ℕ → Words64 (stepWords (whiteHalf 2))}
    {u : ℕ → Words64 3} (hk : k = 0) (hn : n % 32 = 0) (g : ZV k → α) (y : ZV k) :
    Batch.feed hb w u n k t g = some (g y) := by
  subst hk
  rw [Batch.feed_full hn]
  exact congrArg (fun z => some (g z)) (funext fun i => i.elim0)

private theorem stuck {α : Type} {k t : ℕ} {w : ℕ → Words64 (stepWords (whiteHalf 2))}
    {u : ℕ → Words64 3} (hk : 0 < k) (g : ZV k → α) :
    Batch.feed hb w u 0 k t g = none := by
  rw [Batch.feed_zero,ite_eq_right (by omega)]

/-- The remaining `d` ballots of a warp agree with a trace that extends `pre`. -/
private theorem run : ∀ (d : ℕ) (a : Round) (k t : ℕ), d + a.index = 24 → k + a.made = 128 →
    t + a.used = 24 → 0 < d → 0 < k → ∀ pre : ℕ → ℤ, ∃ bad out, Trace a bad out ∧
      (∀ i < a.made, out i = pre i) ∧ ∀ {α : Type} (g : ZV k → α),
        Batch.feed hb (fun i _ => a.word i) a.extra (d*32) k t g =
          if bad then none else some (g fun i => out (a.made+i.val)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ h; exact absurd h (lt_irrefl _)
  | succ d ih =>
    intro a k t hd hk ht _ pos pre
    have step : ∀ {α : Type} (g : ZV k → α),
        Batch.feed hb (fun i _ => a.word i) a.extra ((d+1)*32) k t g =
          if t < Batch.need a.requests then none
          else Batch.feed hb (fun i _ => a.word (32+i))
            (fun i => a.extra (Batch.need a.requests + i)) (d*32) (k - a.values.length)
            (t - Batch.need a.requests) fun rest => g (Batch.prepend a.values rest) := by
      intro α g
      rw [Nat.succ_mul]
      exact one hb Candidate.white_half a t d pos g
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
        have hw : (fun (i : ℕ) (_ : Fin (stepWords (whiteHalf 2))) => a.word (32+i)) =
            fun i _ => a.next.word i := by
          funext i _
          change a.tape (a.row*840+a.index*32+(32+i)) = a.tape (a.row*840+(a.index+1)*32+i)
          congr 1
          omega
        have hu : (fun i => a.extra (Batch.need a.requests + i)) = a.next.extra := by
          funext i
          change suffix a.tape a.row (a.used + (Batch.need a.requests + i)) =
            suffix a.tape a.row (a.spent + i)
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
        rw [step,ite_eq_right (by omega),Nat.zero_mul,stuck (by omega)]
        rfl
    · refine ⟨false,a.fill pre,.full fit (by omega) values,
        fun i h => a.fill_below pre h,fun g => ?_⟩
      rw [step,ite_eq_right (by omega),
        done (by omega) (Nat.mul_mod_left _ _) _ (fun i => a.fill pre (a.count+i.val)),
        glue _ values fun _ => rfl]
      rfl

/-- The trace of a warp from its first ballot agrees with the white reader on the row. -/
theorem trace (f : Tape) (k : Fin ((136+31)*8)) : ∃ bad out,
    Trace ⟨f,k.val,0,0,0⟩ bad out ∧
    Geometric.readWhite (show 2 ≤ 2 by decide) (tapes f k) =
      if bad then none else some (fun i => out i.val) := by
  obtain ⟨bad,out,tr,_,eq⟩ := run 24 ⟨f,k.val,0,0,0⟩ 128 24 rfl rfl rfl
    (by decide) (by decide) (fun _ => 0)
  refine ⟨bad,out,tr,?_⟩
  have tape : tapes f k =
      ((fun i : Fin 768 => (fun _ => (⟨f,k.val,0,0,0⟩ : Round).word i.val :
          Words64 (stepWords (whiteHalf 2))),
        fun i : Fin 24 => (⟨f,k.val,0,0,0⟩ : Round).extra i.val) :
        Geometric.WhiteTape 2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [proposal_at]
      funext _
      change f (k.val*840+i.val) = f (k.val*840+0*32+i.val)
      exact congrArg f (by omega)
    · rw [suffix_at]
      change suffix f k.val i.val = suffix f k.val (0+i.val)
      rw [Nat.zero_add]
  rw [tape]
  have key := eq (α := ZV 128) id
  simp only [Nat.zero_add,id] at key
  exact key

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
