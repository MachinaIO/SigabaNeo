import SigabaNeoStd.Lattices.GPU.Trapdoor.Reader
import SigabaNeoStd.Lattices.GPU.Trapdoor.Column

/-!
# Word budgets of the two scalar streams

Gadget draws consume one or two words and a further three on a tie.
White draws instead have a shared reserve per warp. All 32 lanes of
the last ballot count against that reserve, including lanes past the
128th accepted coefficient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

namespace Geometric

variable {α : Type} {k h n b w maxWords : ℕ} {s : ℝ}

def columnStep (b n : ℕ) := max (stepWords (gadgetHalf b)) (stepWords (liftHalf b n))

def columnWords (b w : ℕ) :=
  (576 + 8*w) * columnStep b (Nat.clog b 2013265921 - 1) + 3*24

def slot {c : ℝ} (f : Source s c h) (p : Scale s h) (hf : Double.PTX.Supported f)
    (hw : stepWords h ≤ maxWords) :
    Slot (1/2^18) maxWords (@proposal s c h p.ne) := by
  let := p.ne
  refine ⟨stepWords h, by unfold stepWords; split <;> decide, hw, request f, ?_, ?_⟩
  · rw [request_law f hf]
    exact marked_proj f p
  · rw [request_law f hf]
    exact marked_sparse f p

def batchScript (f : Source s 0 h) (p : Scale s h) (hf : Double.PTX.Supported f)
    (hw : stepWords h ≤ maxWords)
    (n : ℕ) (next : ZV n → Plan α k) (rest : ∀ y, Script (1/2^18) maxWords (next y)) :
    Script (1/2^18) maxWords (batch p n next) := by
  induction n with
  | zero => exact rest 0
  | succ n ih =>
    rw [batch]
    exact .step (slot f p hf hw) (fun z ↦ ih _ (fun y ↦ rest (Fin.cons z y)))

theorem digitStep_le (b n : ℕ) : stepWords (digitHalf b) ≤ columnStep b n := by
  have hd : stepWords (digitHalf b) = 1 := by
    unfold digitHalf
    split <;> decide
  rw [hd, columnStep]
  refine le_trans ?_ (le_max_left _ _)
  unfold stepWords
  split <;> decide

variable (pr : Radix 2013265921 b n (Profile.G b) 0)

def descendingScript (i : ℕ) (hi : i ≤ n) (x : ℤ) (finish : ZV (i+1) → α) :
    Script (1/2^18) (columnStep b n) (descending pr i hi x finish) := by
  induction i generalizing x with
  | zero =>
    rw [descending]
    exact .done _
  | succ i ih =>
    rw [descending]
    have hw := (Nat.pow_le_pow_right (show 0 < b by have := pr.base; omega) hi).trans_lt pr.minimal
    exact .step (slot (Source.digit b i x pr.base hw) (digit_scale pr i hi)
      (Double.PTX.digit_supported pr hi x) (digitStep_le b n))
      (fun _ ↦ ih _ _ _)

def columnScript (r : ℕ) (v : ZMod 2013265921) :
    Script (1/2^18) (columnStep b n) (column pr r v) :=
  batchScript (Source.extra b) (gadget_scale pr.base) (Double.PTX.extra_supported pr.base)
      (le_max_left _ _) r _ fun y ↦
    let u := v - (b:ZMod 2013265921)^(n+1) * (Digits.total b y : ZMod 2013265921)
    .step (slot (Source.lift pr u) (lift_scale pr) (Double.PTX.lift_supported pr u)
        (le_max_right _ _)) fun _ ↦
      descendingScript pr n le_rfl _ _

def gadgetScript (p : Profile 2013265921 b w (Profile.G b) 0) (v : ZMod 2013265921) :
    Script (1/2^18) (columnStep b (Nat.clog b 2013265921 - 1)) (gadgetPlan p v) := by
  let castScript {m c : ℕ} (a : Plan (ZV m) m) (e : m = w) (sc : Script (1/2^18) c a) :
      Script (1/2^18) c (e ▸ a : Plan (ZV w) w) := by subst m; exact sc
  exact castScript _ p.count (columnScript p.prefixRadix _ v)

end Geometric

section Warp

variable {α : Type} {k maxWords : ℕ} {p : Plan α k} {ε : ℝ≥0∞}

/-- A completed draw only inspects remaining flags of its current ballot. -/
def warp (pad : PMF Bool) : ℕ → ℕ → {k : ℕ} → {p : Plan α k} →
    Script ε maxWords p → PMF (Option α)
  | _, 0, _, _, _ => PMF.pure none
  | 0, _+1, _, _, .done x => PMF.pure (some x)
  | 0, _+1, _, _, .step _ _ => PMF.pure none
  | n+1, t+1, _, _, .done x =>
      if (n+1) % 32 = 0 then PMF.pure (some x)
      else pad.bind fun b ↦ warp pad n (if b then t else t+1) (.done x)
  | n+1, t+1, _, _, .step slot rest =>
      slot.μ.bind fun y ↦
        let left := if y.2 then t else t+1
        match y.1 with
        | none => warp pad n left (.step slot rest)
        | some z => warp pad n left (rest z)

theorem warp_reserve {pad : PMF Bool} (hp : pad true ≤ ε) (sc : Script ε maxWords p)
    (n t : ℕ) : Reserve ε p n t (warp pad n t sc) := by
  induction n generalizing k p sc t with
  | zero =>
    cases t with
    | zero => rw [warp]; exact .cap _ _ (by simp)
    | succ t =>
      cases sc with
      | done x => rw [warp]; exact .done _ _ _
      | step slot rest => rw [warp]; exact .extra _ (by simp)
  | succ n ih =>
    cases t with
    | zero => rw [warp]; exact .cap _ _ (by simp)
    | succ t =>
      cases sc with
      | done x =>
        rw [warp]
        split
        · exact .done _ _ _
        · exact .pad pad hp _ (fun _ _ ↦ ih _ _)
      | step slot rest =>
        rw [warp]
        exact .step slot.μ slot.proj slot.sparse _ (fun _ _ ↦ ih _ _) (fun _ _ _ ↦ ih _ _)

end Warp

namespace Geometric

variable {b : ℕ} (hb : 2 ≤ b)

def whiteSlot := slot (Source.white b) (white_scale hb) (Double.PTX.white_supported hb) le_rfl

def whiteStream :=
  warp ((whiteSlot hb).μ.map Prod.snd) 768 25
    (batchScript (Source.white b) (white_scale hb) (Double.PTX.white_supported hb)
      le_rfl 128 Plan.done Script.done)

theorem whiteStream_reserve :
    Reserve (1/2^18) (batch (white_scale hb) 128 Plan.done) 768 25 (whiteStream hb) := by
  apply warp_reserve
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact (whiteSlot hb).sparse

theorem whiteStream_close :
    CloseTo (whiteStream hb) ((vector fun _ : Fin 128 ↦ scalar (white_scale hb).width 0).map some)
      (1/2^168) := by
  refine ((whiteStream_reserve hb).close (whiteBatch_close hb)).mono ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul]

theorem whiteStream_bound {hb : 2 ≤ b} {y : ZV 128}
    (hy : some y ∈ (whiteStream hb).support) (i : Fin 128) :
    |(y i:ℝ)| ≤ 8 * Profile.S b := by
  obtain ⟨z, hz, he⟩ := batch_reach (white_scale hb)
    (next := Plan.done) (n := 128) ((whiteStream_reserve hb).reach hy)
  cases he
  rw [white_eq]
  linarith [hz i]

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
