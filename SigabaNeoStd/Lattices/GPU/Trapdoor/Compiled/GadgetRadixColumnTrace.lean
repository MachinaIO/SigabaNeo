import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixBounds

/-!
# The trace of `sample_g` on one syndrome coefficient for any radix

The redundant digits are drawn first, from the lowest extra index
upwards. The lift follows on the reduced syndrome. The descending loop
then updates the signed accumulator after each accepted digit and
resumes at the position following the scalar draw. Any failed draw ends
the column. The exact last remainder supplies digit zero.

The constructors also record the two integer range tests of `sample_g`,
which pass on every reachable accumulator.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped ENNReal

noncomputable section

variable {α : Type} {b n stop : ℕ} (pr : Radix 2013265921 b n (G b) 0) {f : Tape}

/-- The loop `for (i = K; i < W; ++i)`. The first digit drawn has index
zero among the extras. The result holds the digits and the next position. -/
inductive Extras (f : Tape) (stop : ℕ) : (r : ℕ) → ℕ → Option (ZV r × ℕ) → Prop
  | done {k} : Extras f stop 0 k (some (0,k))
  | failed {r k} (draw : Draw f stop (extraSlot pr) k none) : Extras f stop (r+1) k none
  | more {r k z l o} (draw : Draw f stop (extraSlot pr) k (some (z,l)))
      (rest : Extras f stop r l o) :
      Extras f stop (r+1) k (o.map fun u => ((Fin.cons z u.1 : ZV (r+1)),u.2))

theorem extras (f : Tape) (stop r k : ℕ) : ∃ o, Extras pr f stop r k o := by
  induction r generalizing k with
  | zero => exact ⟨_,.done⟩
  | succ r ih =>
    obtain ⟨o,h⟩ := draw f stop (extraSlot pr) k
    rcases o with _ | ⟨z,l⟩
    · exact ⟨_,.failed h⟩
    · obtain ⟨_,rest⟩ := ih l
      exact ⟨_,.more h rest⟩

variable {pr}

theorem Extras.run {c r k : ℕ} {o : Option (ZV r × ℕ)} (tr : Extras pr f stop r k o)
    (next : ZV r → Plan α c) (rest : ∀ y, Script (1/2^18) (columnStep b n) (next y)) :
    (cursor f stop k).run (batchScript (Source.extra b) (gadget_scale pr.base)
      (Double.PTX.extra_supported pr.base) (le_max_left _ _) r next rest) =
      o.bind fun u => (cursor f stop u.2).run (rest u.1) := by
  induction tr with
  | done => rfl
  | failed draw =>
    exact draw.run (fun z => batchScript (Source.extra b) (gadget_scale pr.base)
      (Double.PTX.extra_supported pr.base) (le_max_left _ _) _
      (fun y => next (Fin.cons z y)) (fun y => rest (Fin.cons z y)))
  | @more r k z l o draw _ ih =>
    refine (draw.run (fun z => batchScript (Source.extra b) (gadget_scale pr.base)
      (Double.PTX.extra_supported pr.base) (le_max_left _ _) _
      (fun y => next (Fin.cons z y)) (fun y => rest (Fin.cons z y)))).trans ?_
    refine (ih _ _).trans ?_
    cases o <;> rfl

theorem Extras.position {r k l : ℕ} {o : Option (ZV r × ℕ)} {y : ZV r}
    (tr : Extras pr f stop r k o) (ok : o = some (y,l)) :
    k ≤ l ∧ (k ≤ stop → l ≤ stop) := by
  induction tr generalizing l with
  | done => cases ok; exact ⟨le_rfl,id⟩
  | failed => contradiction
  | @more r k z t o draw _ ih =>
    have p := draw.position rfl
    cases o with
    | none => contradiction
    | some u =>
      cases ok
      have q := ih rfl
      exact ⟨by omega,fun _ => q.2 p.2⟩

theorem Extras.range {r k l : ℕ} {o : Option (ZV r × ℕ)} {y : ZV r}
    (tr : Extras pr f stop r k o) (ok : o = some (y,l)) (t : Fin r) :
    |y t| ≤ 8 * 2^gLog b := by
  induction tr generalizing l with
  | done => exact t.elim0
  | failed => contradiction
  | @more r k z e o draw _ ih =>
    cases o with
    | none => contradiction
    | some u =>
      cases ok
      cases t using Fin.cases with
      | zero => simpa using extra_bound pr draw
      | succ t => simpa using ih rfl t

variable (pr)

/-- The loop `for (i = K-1; i; --i)` on the accumulator `x`, followed by
the test of the last remainder. -/
inductive Descent (f : Tape) (stop : ℕ) : (i : ℕ) → ℕ → ℤ → Option (ZV (i+1)) → Prop
  | last {k x} (range : |x| ≤ 64 * 2^gLog b) : Descent f stop 0 k x (some (fun _ => x))
  | failed {i k x} (hi : i < n) (bound : Bounded b (i+1) x)
      (draw : Draw f stop (digitSlot pr i hi x) k none) : Descent f stop (i+1) k x none
  | more {i k x j l z} (hi : i < n) (bound : Bounded b (i+1) x)
      (draw : Draw f stop (digitSlot pr i hi x) k (some (j,l)))
      (range : |j| ≤ 64 * 2^gLog b)
      (rest : Descent f stop i l (Digits.remaining b i x j) z) :
      Descent f stop (i+1) k x (z.map (fun u => Fin.snoc u j))

theorem descent (f : Tape) (stop i : ℕ) (hi : i ≤ n) (k : ℕ) (x : ℤ) (hx : Bounded b i x) :
    ∃ z, Descent pr f stop i k x z := by
  induction i generalizing k x with
  | zero => exact ⟨_,.last hx.last⟩
  | succ i ih =>
    obtain ⟨o,h⟩ := draw f stop (digitSlot pr i hi x) k
    rcases o with _ | ⟨j,l⟩
    · exact ⟨_,.failed hi hx h⟩
    · have c := digit_bound pr hi hx h
      obtain ⟨_,rest⟩ := ih (Nat.le_of_succ_le hi) l (Digits.remaining b i x j) c.2
      exact ⟨_,.more hi hx h c.1 rest⟩

variable {pr}

private theorem run_done (u : Lanes.Cursor) (x : α) (m : ℕ) :
    u.run (Script.done x : Script (1/2^18) m _) = some x := by
  unfold Lanes.Cursor.run Script.read
  generalize u.left = c
  cases c <;> rfl

theorem Descent.run {i k : ℕ} {x : ℤ} {z : Option (ZV (i+1))}
    (tr : Descent pr f stop i k x z) (hi : i ≤ n) (finish : ZV (i+1) → α) :
    (cursor f stop k).run (descendingScript pr i hi x finish) = z.map finish := by
  induction tr with
  | @last k x =>
    exact run_done (cursor f stop k) (finish (fun _ => x)) (columnStep b n)
  | @failed i k x h _ draw =>
    exact draw.run
      (fun j => descendingScript pr i (Nat.le_of_succ_le h) (Digits.remaining b i x j)
        (fun u => finish (Fin.snoc u j)))
  | @more i k x j l z h _ draw _ rest ih =>
    have eq := draw.run
      (fun j => descendingScript pr i (Nat.le_of_succ_le h) (Digits.remaining b i x j)
        (fun u => finish (Fin.snoc u j)))
    refine eq.trans ?_
    rw [Option.map_map]
    exact ih (Nat.le_of_succ_le h) (fun u => finish (Fin.snoc u j))

/-- Every stored digit of a completed descent passed its range test. -/
theorem Descent.range {i k : ℕ} {x : ℤ} {o : Option (ZV (i+1))} {z : ZV (i+1)}
    (tr : Descent pr f stop i k x o) (ok : o = some z) (t : Fin (i+1)) :
    |z t| ≤ 64 * 2^gLog b := by
  induction tr with
  | last range => cases ok; exact range
  | failed => contradiction
  | @more i k x j l o hi bound draw range rest ih =>
    cases o with
    | none => contradiction
    | some u =>
      cases ok
      cases t using Fin.lastCases with
      | last => simpa using range
      | cast t => simpa using ih rfl t

/-- The digits of a completed descent recompose the accumulator exactly. -/
theorem Descent.total {i k : ℕ} {x : ℤ} {o : Option (ZV (i+1))} {z : ZV (i+1)}
    (tr : Descent pr f stop i k x o) (ok : o = some z) : Digits.total b z = x := by
  induction tr with
  | last => cases ok; simp [Digits.total]
  | failed => contradiction
  | @more i k x j l o hi bound draw range rest ih =>
    cases o with
    | none => contradiction
    | some u =>
      cases ok
      have ht := ih (z := u) rfl
      unfold Digits.total at ht ⊢
      unfold Digits.remaining at ht
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.val_castSucc,Fin.snoc_last,Fin.val_last,
        ht,sub_add_cancel]

variable (pr)

/-- One call of `sample_g` on the syndrome `v` with `r` redundant digits. -/
inductive Column (f : Tape) (stop r : ℕ) (v : ZMod 2013265921) :
    Option (ZV (n+1+r)) → Prop
  | extras (ex : Extras pr f stop r 0 none) : Column f stop r v none
  | lift {y k} (ex : Extras pr f stop r 0 (some (y,k)))
      (draw : Draw f stop (liftSlot pr (residue b n v y)) k none) : Column f stop r v none
  | descent {y k j l z} (ex : Extras pr f stop r 0 (some (y,k)))
      (draw : Draw f stop (liftSlot pr (residue b n v y)) k (some (j,l)))
      (rest : Descent pr f stop n l (Radix.liftTarget (residue b n v y) j) z) :
      Column f stop r v (z.map fun x => Fin.append x y)

/-- `sample_g` terminates on every tape. -/
theorem column (f : Tape) (stop r : ℕ) (v : ZMod 2013265921) :
    ∃ z, Column pr f stop r v z := by
  obtain ⟨o,ex⟩ := extras pr f stop r 0
  rcases o with _ | ⟨y,k⟩
  · exact ⟨_,.extras ex⟩
  obtain ⟨o,h⟩ := draw f stop (liftSlot pr (residue b n v y)) k
  rcases o with _ | ⟨j,l⟩
  · exact ⟨_,.lift ex h⟩
  obtain ⟨_,rest⟩ := descent pr f stop n le_rfl l _ (lift_bound pr h).2
  exact ⟨_,.descent ex h rest⟩

variable {pr}

/-- A trace determines the value of the circuit's column script. -/
theorem Column.run {r : ℕ} {v : ZMod 2013265921} {z : Option (ZV (n+1+r))}
    (tr : Column pr f stop r v z) : (cursor f stop 0).run (columnScript pr r v) = z := by
  unfold columnScript
  cases tr with
  | extras ex => exact ex.run _ _
  | @lift y k ex draw =>
    refine (ex.run _ _).trans ?_
    exact draw.run (fun j => descendingScript pr n le_rfl
      (Radix.liftTarget (residue b n v y) j) (fun x => Fin.append x y))
  | @descent y k j l z ex draw rest =>
    refine (ex.run _ _).trans ?_
    refine (draw.run (fun j => descendingScript pr n le_rfl
      (Radix.liftTarget (residue b n v y) j) (fun x => Fin.append x y))).trans ?_
    exact rest.run le_rfl _

theorem Column.unique {r : ℕ} {v : ZMod 2013265921} {z z' : Option (ZV (n+1+r))}
    (a : Column pr f stop r v z) (c : Column pr f stop r v z') : z = z' :=
  a.run.symm.trans c.run

variable (pr)

/-- The circuit's column script follows the trace, including each failure. -/
theorem column_run (f : Tape) (stop r : ℕ) (v : ZMod 2013265921) :
    Column pr f stop r v ((cursor f stop 0).run (columnScript pr r v)) := by
  obtain ⟨z,tr⟩ := column pr f stop r v
  rw [tr.run]
  exact tr

variable {pr}

/-- Every digit of a returned column is within the signed range test. -/
theorem Column.range {r : ℕ} {v : ZMod 2013265921} {o : Option (ZV (n+1+r))}
    {z : ZV (n+1+r)} (tr : Column pr f stop r v o) (ok : o = some z) (t : Fin (n+1+r)) :
    |z t| ≤ 64 * 2^gLog b := by
  cases tr with
  | extras | lift => contradiction
  | @descent y k j l o ex draw rest =>
    cases o with
    | none => contradiction
    | some u =>
      cases ok
      cases t using Fin.addCases with
      | left t => simpa using rest.range rfl t
      | right t =>
        have := ex.range rfl t
        have pos : (0:ℤ) ≤ 2^gLog b := by positivity
        simp only [Fin.append_right]
        omega

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace
