import SigabaNeoStd.Lattices.NTT.Levels
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Words
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Ownership

/-!
# Two transform tables and the CUDA butterflies

A stored residue is represented by the canonical word `v.val`. The result
bounds for the three arithmetic helpers justify using this representation
between levels. Each butterfly reads the power selected by its two lane
indices, with the same exponent in both directions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open SigabaNeo.Lattices.NTT
open Cslib SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile
noncomputable section

structure Table (p : ℕ) where
  base : ℕ
  scale : ℕ
  valid : 2 < p
  small : p < 2^31
  base_lt : base < p
  scale_lt : scale < p
  root : (base : ZMod p)^1024 = -1
  inv : (1024 : ZMod p) * scale = 1

def mainTable : Table 2013265921 :=
  ⟨1340477990, 2011299841, by decide, q_lt, by decide, by decide,
    by rw [Nat.cast_ofNat]; exact Profile.root_pow, by rw [Nat.cast_ofNat]; exact q_scale⟩

def auxTable : Table 1811939329 :=
  ⟨1154101769, 1810169857, by decide, aux_lt, by decide, by decide,
    by rw [Nat.cast_ofNat]; exact aux_root_pow, by rw [Nat.cast_ofNat]; exact aux_scale⟩

namespace Table
variable {p : ℕ} [Fact p.Prime] (t : Table p)

def entry (f : Bool) (e : ℕ) := power p t.base (if f then e else 2048-e)

omit [Fact p.Prime] in
theorem entry_lt (f : Bool) {e : ℕ} (he : e < 1024) : t.entry f e < p := by
  have := t.small
  exact power_lt (by have := t.valid; omega) (by omega) (t.base_lt.trans (by omega))
    (by split <;> omega)

def rootFor (f : Bool) : ZMod p := if f then t.base else (t.base : ZMod p)⁻¹

theorem entry_eq (f : Bool) {e : ℕ} (he : e < 1024) :
    (t.entry f e : ZMod p) = t.rootFor f ^ e := by
  have := t.small
  simp only [entry, power_cast (show 1 < p by have := t.valid; omega)
    (show p < 2^32 by omega) (t.base_lt.trans (by omega))
    (show (if f then e else 2048-e) < 2^32 by split <;> omega)]
  cases f
  · simp only [rootFor, Bool.false_eq_true, ↓reduceIte, inv_pow]
    exact eq_inv_of_mul_eq_one_left (inverse_pow t.root (by omega : e ≤ 2*1024))
  · rfl

/-- Multiply a stored word by an entry using the high word of the
64-bit Shoup constant. -/
def times (a : ZMod p) (w : ℕ) : ZMod p :=
  mulWord a.val w (shoupWord (shoup64 w p)) p

omit [Fact p.Prime] in
private theorem small32 (t : Table p) : p < 2^32 := t.small.trans (by decide)

include t in
theorem times_eq (a : ZMod p) {w : ℕ} (hw : w < p) :
    times a w = a * w := by
  rw [times, mulWord_cast (by have := t.valid; omega) t.small (a.val_lt.trans t.small32) hw,
    ZMod.natCast_zmod_val]

include t in
/-- On both paths the canonical word of a result is the word actually
written by the 32-bit arithmetic. -/
theorem times_val (a : ZMod p) {w : ℕ} (hw : w < p) :
    (times a w).val = mulWord a.val w (shoupWord (shoup64 w p)) p := by
  rw [times, ZMod.val_natCast, shoupWord_shoup64 hw]
  exact Nat.mod_eq_of_lt (mulWord_lt (by have := t.valid; omega) t.small
    (a.val_lt.trans t.small32) hw)

def add (a b : ZMod p) : ZMod p := addWord a.val b.val p
def sub (a b : ZMod p) : ZMod p := subWord a.val b.val p

include t in
theorem add_val (a b : ZMod p) : (add a b).val = addWord a.val b.val p := by
  rw [add, ZMod.val_natCast, Nat.mod_eq_of_lt (addWord_lt t.small a.val_lt b.val_lt)]

include t in
theorem sub_val (a b : ZMod p) : (sub a b).val = subWord a.val b.val p := by
  rw [sub, ZMod.val_natCast, Nat.mod_eq_of_lt (subWord_lt t.small a.val_lt b.val_lt)]

include t in
theorem add_eq (a b : ZMod p) : add a b = a + b := by
  rw [add, addWord_cast t.small a.val_lt b.val_lt, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

include t in
theorem sub_eq (a b : ZMod p) : sub a b = a - b := by
  rw [sub, subWord_cast t.small a.val_lt b.val_lt, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

def butterfly (f : Bool) (e : ℕ) (a b : ZMod p) : ZMod p × ZMod p :=
  if f then (add a b, times (sub a b) (t.entry f e))
  else
    let c := times b (t.entry f e)
    (add a c, sub a c)

def exponent (h i : ℕ) := 2 * i * (1024 / (2*h))

/-- The staged power at this register lane is exactly the scalar power
for the local index in the current subarray. -/
theorem lane {s l g k : ℕ} (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1)
    (hg : g < 256) (hk : k < 4) (h : Ownership.Lower l k) (f : Bool) (a b : ZMod p) :
    let i := Ownership.position s g k
    let n := Ownership.half s l
    t.butterfly f (Ownership.staged (Ownership.twiddle s l i)) a b =
      t.butterfly f (exponent n (i%n)) a b := by
  dsimp only [exponent]
  rw [(Ownership.butterfly hs hl hg hk h).2.2.2.2.2.1]

def levelRoot (f : Bool) (k : ℕ) : ZMod p := (t.rootFor f ^ 2) ^ (1024 / 2^k)

theorem step {k i : ℕ} (hi : i < 2^k) (f : Bool) (a b : ZMod p) :
    t.butterfly f (exponent (2^k) i) a b =
    let w := t.levelRoot f (k+1) ^ i
    if f then (a+b, (a-b)*w) else (a+b*w, a-b*w) := by
  have he : exponent (2^k) i < 1024 := by
    unfold exponent
    by_cases h : 1024 / (2 * 2^k) = 0
    · simp [h]
    · exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 2))
        (Nat.pos_of_ne_zero h)).trans_le (Nat.mul_div_le _ _)
  have hw : t.rootFor f ^ exponent (2^k) i = t.levelRoot f (k+1) ^ i := by
    unfold levelRoot exponent
    rw [pow_succ' 2 k, ← pow_mul, ← pow_mul, show 2*i*(1024/(2*2^k)) =
      2*(1024/(2*2^k)*i) by ring]
  simp only [butterfly, add_eq t, sub_eq t, times_eq t _ (t.entry_lt f he), t.entry_eq f he, hw]

theorem next_root (f : Bool) {k : ℕ} (hk : k < 10) :
    t.levelRoot f (k+1) ^ 2 = t.levelRoot f k := by
  have h : 1024 / 2^(k+1) * 2 = 1024 / 2^k := by interval_cases k <;> decide
  rw [levelRoot, levelRoot, ← pow_mul, h]

/-- Forward levels on canonical words. The two child transforms store
the low and high contiguous halves of the same shared-memory tile. -/
def down : ℕ → (ℕ → ZMod p) → ℕ → ZMod p
  | 0, x, _ => x 0
  | k+1, x, j =>
    let pair := fun i ↦ t.butterfly true (exponent (2^k) i) (x i) (x (2^k+i))
    if j < 2^k then down k (fun i ↦ (pair i).1) j
    else down k (fun i ↦ (pair i).2) (j-2^k)

/-- Inverse levels in the reverse order, with one multiply on the upper input. -/
def up : ℕ → (ℕ → ZMod p) → ℕ → ZMod p
  | 0, x, _ => x 0
  | k+1, x, i =>
    let j := if i < 2^k then i else i - 2^k
    let pair := t.butterfly false (exponent (2^k) j) (up k x j) (up k (fun a ↦ x (2^k+a)) j)
    if i < 2^k then pair.1 else pair.2

theorem down_eq (k : ℕ) (hk : k ≤ 10) (x y : ℕ → ZMod p) (h : ∀ l < 2^k, x l = y l)
    (j : ℕ) (hj : j < 2^k) : t.down k x j = dif k (t.levelRoot true k) y j := by
  induction k generalizing x y j with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    rw [pow_succ' 2 k] at h hj
    simp only [down, dif, t.next_root true hk]
    split
    · rename_i hlow
      apply ih (by omega) _ _ _ j hlow
      intro i hi
      simp only [t.step hi, ↓reduceIte, h i (by omega), h (2^k+i) (by omega)]
    · apply ih (by omega) _ _ _ _ (by omega)
      intro i hi
      simp only [t.step hi, ↓reduceIte, h i (by omega), h (2^k+i) (by omega)]

theorem up_eq (k : ℕ) (hk : k ≤ 10) (x : ℕ → ZMod p) (i : ℕ) (hi : i < 2^k) :
    t.up k x i = dit k (t.levelRoot false k) x i := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' 2 k] at hi
    have hj : (if i < 2^k then i else i - 2^k) < 2^k := by split <;> omega
    simp only [up, dit, t.next_root false hk, t.step hj, ih (by omega) _ _ hj]
    split <;> rfl

def transform (x : Negacyclic (ZMod p) 1024) (j : Fin 1024) : ZMod p :=
  t.down 10 (fun i ↦ times (x.coeffs (Fin.ofNat 1024 i)) (t.entry true i)) j

def restore (x : Fin 1024 → ZMod p) : Negacyclic (ZMod p) 1024 :=
  .ofCoeffs fun i ↦ times (times (t.up 10 (fun j ↦ x (Fin.ofNat 1024 j)) i) t.scale)
    (t.entry false i)

theorem transform_eq (x : Negacyclic (ZMod p) 1024) :
    t.transform x = forward 10 (t.base : ZMod p) x := by
  funext j
  unfold transform forward
  have hr : t.levelRoot true 10 = (t.base : ZMod p)^2 := by
    rw [levelRoot, show 1024 / 2^10 = 1 by decide, pow_one]
    rfl
  rw [← hr]
  refine t.down_eq _ (by decide) _ _ ?_ _ j.isLt
  intro i hi
  rw [t.times_eq _ (t.entry_lt _ hi), t.entry_eq true hi, mul_comm]
  rfl

theorem restore_eq (x : Fin 1024 → ZMod p) :
    t.restore x = inverse 10 (t.base : ZMod p) t.scale x := by
  apply Negacyclic.coeffs_injective
  funext i
  have hr : t.levelRoot false 10 = (t.base : ZMod p)⁻¹^2 := by
    rw [levelRoot, show 1024 / 2^10 = 1 by decide, pow_one]
    rfl
  simp only [restore, inverse, Negacyclic.coeffs_ofCoeffs, t.times_eq _ (t.entry_lt false i.isLt),
    t.times_eq _ t.scale_lt, t.entry_eq false i.isLt, t.up_eq 10 (by decide) _ _ i.isLt, hr]
  rfl

theorem scale_eq : (2^10 : ZMod p) * t.scale = 1 := by
  rw [show (2^10 : ZMod p) = 1024 by norm_num]
  exact t.inv

theorem restore_transform (x : Negacyclic (ZMod p) 1024) : t.restore (t.transform x) = x := by
  rw [t.restore_eq, t.transform_eq]
  exact inverse_forward (k := 10) (t.base : ZMod p) (t.scale : ZMod p) t.root t.scale_eq x

end Table
end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform
