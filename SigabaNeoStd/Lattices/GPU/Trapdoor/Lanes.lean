import SigabaNeoStd.Lattices.Trapdoor.MP12.ReadScript
import SigabaNeoStd.GPU.Lachesis.Model.Syntax

/-!
# Eight-lane ballots in `GadgetStream::sample`

A group inspects eight disjoint prefixes of the same scalar trial. Only
the earliest direct acceptance or unresolved prefix advances the script.
In particular, a rejected tie consumes its three words before any later
proposal is examined again. An incomplete lane casts no vote.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

namespace Lanes
variable {α : Type} {m k : ℕ} {ε : ℝ≥0∞} {p : Plan α k}
  {trial : PMF (Option ℤ)} {next : ℤ → Plan α k}

/-- Extra fuel does not extend a word tape. Every slot consumes at least
one word and the tie branch consumes three more. -/
private theorem stable (f : ℕ) (s : Script ε m p) (n g : ℕ) (hf : n ≤ f) (hg : n ≤ g)
    (v : Words64 n) : Script.readAux f s n v = Script.readAux g s n v := by
  induction f generalizing n g k p with
  | zero =>
    cases s with
    | done => simp [Script.readAux]
    | step slot rest =>
      have := slot.positive
      cases g <;> simp [Script.readAux, show n < slot.words by omega]
  | succ f ih =>
    cases s with
    | done => simp [Script.readAux]
    | step slot rest =>
      have hw := slot.positive
      cases g with
      | zero => simp [Script.readAux, show n < slot.words by omega]
      | succ g =>
        rw [Script.readAux, Script.readAux]
        by_cases h : n < slot.words
        · simp only [h, ↓reduceDIte]
        simp only [h, ↓reduceDIte]
        cases slot.read (cut slot.words (not_lt.mp h) v).1 with
        | now z =>
          cases z <;> simp only [Request.resume] <;> exact ih _ _ _ (by omega) (by omega) _
        | tie resolve =>
          simp only [Request.resume]
          split
          · rfl
          · rename_i ht
            cases resolve (cut 3 (not_lt.mp ht) (cut slot.words (not_lt.mp h) v).2).1 <;>
              exact ih _ _ _ (by omega) (by omega) _

structure Cursor where
  stop : ℕ
  pos : ℕ
  word : ℕ → Fin (2^64)

namespace Cursor

def ofTape {n : ℕ} (v : Words64 n) : Cursor :=
  ⟨n,0,fun i ↦ if h : i < n then v ⟨i,h⟩ else 0⟩

def left (c : Cursor) := c.stop - c.pos
def skip (c : Cursor) (d : ℕ) := { c with pos := c.pos + d }
def take (c : Cursor) (n : ℕ) : Words64 n := fun i ↦ c.word (c.pos + i.val)

theorem skip_skip (c : Cursor) (a b : ℕ) : (c.skip a).skip b = c.skip (a+b) := by
  simp [skip, Nat.add_assoc]

theorem left_skip (c : Cursor) (a : ℕ) : (c.skip a).left = c.left - a := by
  simp only [left, skip]
  omega

theorem cut_take (c : Cursor) {w n : ℕ} (h : w ≤ n) :
    cut w h (c.take n) = (c.take w, (c.skip w).take (n-w)) := by
  apply Prod.ext
  · rfl
  · funext i
    change c.word (c.pos + (w+i.val)) = c.word (c.pos + w + i.val)
    rw [Nat.add_assoc]

def run (c : Cursor) (s : Script ε m p) := s.read c.left (c.take c.left)

theorem init {n : ℕ} (v : Words64 n) (s : Script ε m p) :
    (ofTape v).run s = s.read n v := by
  have he : (ofTape v).take n = v := by
    funext i
    simp [ofTape, take]
  change s.read n ((ofTape v).take n) = _
  rw [he]

theorem skip_run (c : Cursor) (s : Script ε m p) (a : ℕ) :
    (c.skip a).run s = s.read (c.left-a) ((c.skip a).take (c.left-a)) := by
  unfold run
  rw [left_skip]

theorem short (c : Cursor) (slot : Slot ε m trial) (rest : ∀ z, Script ε m (next z))
    (h : c.left < slot.words) : c.run (.step slot rest) = none := by
  unfold run Script.read
  generalize c.left = n at h ⊢
  cases n <;> simp [Script.readAux, h]

end Cursor

def resume (r : Request) (c : Cursor) (f : Option ℤ → Cursor → Option α) :=
  match r with
  | .now z => f z c
  | .tie g => if c.left < 3 then none else f (g (c.take 3)) (c.skip 3)

def more (slot : Slot ε m trial) (rest : ∀ z, Script ε m (next z)) (z : Option ℤ)
    (c : Cursor) :=
  match z with
  | none => c.run (.step slot rest)
  | some j => c.run (rest j)

private theorem runAt (c : Cursor) {o f : ℕ} (ho : c.left = o) (hf : o ≤ f)
    (s : Script ε m p) : Script.readAux f s o (c.take o) = c.run s := by
  subst o
  exact stable f s _ _ hf le_rfl _

theorem run_step (c : Cursor) (slot : Slot ε m trial) (rest : ∀ z, Script ε m (next z))
    (h : slot.words ≤ c.left) :
    c.run (.step slot rest) =
    resume (slot.read (c.take slot.words)) (c.skip slot.words) (more slot rest) := by
  have hw := slot.positive
  conv_lhs =>
    unfold Cursor.run Script.read
    rw [stable _ _ _ (c.left+1) le_rfl (by omega), Script.readAux, dite_eq_right (not_lt.mpr h)]
  simp only [c.cut_take h]
  cases slot.read (c.take slot.words) with
  | now z =>
    cases z <;> simp only [Request.resume, resume, more] <;>
      exact runAt _ (c.left_skip _) (by omega) _
  | tie g =>
    simp only [Request.resume, resume, Cursor.left_skip]
    by_cases ht : c.left-slot.words < 3
    · simp only [ht, ↓reduceDIte, ↓reduceIte]
    have e := (c.skip slot.words).cut_take (not_lt.mp ht)
    simp only [ht, ↓reduceDIte, ↓reduceIte, e]
    cases g ((c.skip slot.words).take 3) <;> simp only [more] <;>
      exact runAt _ (by rw [Cursor.left_skip, Cursor.left_skip]) (by omega) _

def probe (c : Cursor) (slot : Slot ε m trial) (i : ℕ) : Request :=
  let lane := c.skip (i*slot.words)
  if slot.words ≤ lane.left then slot.read (lane.take slot.words) else .now none

def active : Request → Bool
  | .now none => false
  | _ => true

theorem inactive {r : Request} : active r = false ↔ r = .now none := by
  cases r with
  | now z => cases z <;> simp [active]
  | tie g => simp [active]

/-- All rejected lanes before a winner consume only their prefix.
This also handles a final group containing too few words. -/
theorem bypass (c : Cursor) (slot : Slot ε m trial) (rest : ∀ z, Script ε m (next z))
    (d : ℕ) (h : ∀ i < d, active (probe c slot i) = false) :
    c.run (.step slot rest) = (c.skip (d*slot.words)).run (.step slot rest) := by
  induction d with
  | zero => simp [Cursor.skip]
  | succ d ih =>
    rw [ih (fun i hi ↦ h i (by omega)), Nat.succ_mul, ← Cursor.skip_skip]
    have he := inactive.mp (h d (by omega))
    by_cases hfit : slot.words ≤ (c.skip (d*slot.words)).left
    · simp only [probe, hfit, ↓reduceIte] at he
      rw [run_step _ _ _ hfit, he]
      rfl
    · rw [Cursor.short _ _ _ (not_le.mp hfit),
        Cursor.short _ _ _ (by rw [Cursor.left_skip]; omega)]

/-- Low-to-high ballot bits. The lowest set bit is the only candidate
whose tie suffix, if any, is read. -/
def ballot (vote : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * ballot (vote ∘ Nat.succ) n + (vote 0).toNat

theorem ballot_bit (vote : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    (ballot vote n).testBit i = vote i := by
  induction n generalizing vote i with
  | zero => omega
  | succ n ih =>
    rw [ballot]
    cases i with
    | zero => cases vote 0 <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2),
        show (vote 0).toNat / 2 = 0 by cases vote 0 <;> decide, Nat.add_zero]
      exact ih _ i (by omega)

theorem ballot_bound (vote : ℕ → Bool) (n : ℕ) : ballot vote n < 2^n := by
  induction n generalizing vote with
  | zero => simp [ballot]
  | succ n ih =>
    have := ih (vote ∘ Nat.succ)
    rw [ballot, pow_succ]
    have hv : (vote 0).toNat ≤ 1 := by cases vote 0 <;> decide
    omega

/-- Scan a word from the least significant bit upwards. Return the width
for a zero ballot, corresponding to the full eight-lane skip. -/
def first (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if v.testBit 0 then 0 else 1 + first (v/2) n

theorem first_spec (v n : ℕ) :
    first v n ≤ n ∧ (∀ i < first v n, v.testBit i = false) ∧
      (first v n < n → v.testBit (first v n) = true) := by
  induction n generalizing v with
  | zero => simp [first]
  | succ n ih =>
    obtain ⟨hl,hx,hy⟩ := ih (v/2)
    rw [first]
    split
    · rename_i h
      simp [h]
    · rename_i h
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using h
        | succ i => rw [Nat.testBit_succ]; exact hx _ (by omega)
      · intro hi
        rw [Nat.add_comm, Nat.testBit_add_one]
        exact hy (by omega)

def winner (c : Cursor) (slot : Slot ε m trial) :=
  first (ballot (fun i ↦ active (probe c slot i)) 8) 8

theorem winner_spec (c : Cursor) (slot : Slot ε m trial) :
    winner c slot ≤ 8 ∧ (∀ i < winner c slot, active (probe c slot i) = false) ∧
      (winner c slot < 8 → active (probe c slot (winner c slot)) = true) := by
  let vote := fun i ↦ active (probe c slot i)
  obtain ⟨hl,hx,hy⟩ := first_spec (ballot vote 8) 8
  exact ⟨hl, fun i hi ↦ (ballot_bit vote 8 i (hi.trans_le hl)).symm.trans (hx i hi),
    fun hi ↦ (ballot_bit vote 8 _ hi).symm.trans (hy hi)⟩

/-- One iteration evaluates eight prefixes. The winning lane consumes
only the words through its own prefix, then an optional suffix. -/
def groups : ℕ → {k : ℕ} → {p : Plan α k} → Script ε m p → Cursor → Option α
  | _, _, _, .done x, _ => some x
  | 0, _, _, .step _ _, _ => none
  | f+1, _, _, .step slot rest, c =>
    if c.left < slot.words then none else
      let j := winner c slot
      if j = 8 then groups f (.step slot rest) (c.skip (8*slot.words))
      else resume (probe c slot j) (c.skip ((j+1)*slot.words)) fun z u ↦
        match z with
        | none => groups f (.step slot rest) u
        | some y => groups f (rest y) u

theorem groups_eq (f : ℕ) (s : Script ε m p) (c : Cursor) (h : c.left ≤ f) :
    groups f s c = c.run s := by
  induction f generalizing k p c with
  | zero =>
    cases s with
    | done => simp [groups, Cursor.run, Script.read, Script.readAux]
    | step slot rest =>
      have := slot.positive
      rw [Cursor.short _ _ _ (by omega), groups]
  | succ f ih =>
    cases s with
    | done => simp [groups, Cursor.run, Script.read, Script.readAux]
    | step slot rest =>
      have hw := slot.positive
      rw [groups]
      split
      · rename_i hh
        exact (Cursor.short _ _ _ hh).symm
      obtain ⟨hj,hn,ha⟩ := winner_spec c slot
      rw [bypass c slot rest _ hn]
      generalize winner c slot = j at hj ha ⊢
      dsimp only
      split
      · rename_i h8
        subst j
        exact ih _ _ (by rw [Cursor.left_skip]; omega)
      · have hit := ha (by omega)
        have he : slot.words ≤ (c.skip (j*slot.words)).left := by
          by_contra h'
          simp only [probe, h', ↓reduceIte, active] at hit
          contradiction
        rw [run_step _ _ _ he, Nat.succ_mul, ← Cursor.skip_skip]
        simp only [probe, he, ↓reduceIte]
        have hr : ((c.skip (j*slot.words)).skip slot.words).left ≤ f := by
          rw [Cursor.left_skip, Cursor.left_skip]
          omega
        cases slot.read ((c.skip (j*slot.words)).take slot.words) with
        | now z =>
          cases z <;> simp only [resume, more] <;> exact ih _ _ hr
        | tie g =>
          simp only [resume]
          split
          · rfl
          · cases g (((c.skip (j*slot.words)).skip slot.words).take 3) <;>
              simp only [more] <;> exact ih _ _ (by rw [Cursor.left_skip]; omega)

def read (s : Script ε m p) (n : ℕ) (v : Words64 n) := groups n s (Cursor.ofTape v)

theorem read_eq (s : Script ε m p) (n : ℕ) : read s n = s.read n := by
  funext v
  exact (groups_eq n s _ (by simp [Cursor.left, Cursor.ofTape])).trans (Cursor.init v s)

end Lanes

end
end SigabaNeo.Lattices.GPU.Trapdoor
