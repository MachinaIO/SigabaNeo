import PE.ExpLUT.ReductionOracleSelMidSamp
import PE.ExpLUT.HidingCoins

/-!
# The middle of `sel`: assembling the coins

`run_coins8`: eight draws of fair coins followed by a computation that never fails is the image of
one uniform bit string, cut into the eight blocks. Generic version `run_bindCoins` over a list of
block sizes.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Graph Cslib Arch Dim Arch.EncRun

/-- Draw blocks of coins of the sizes `as`, then continue with the list of blocks. -/
def bindCoins {α : Type} : List ℕ → (List (List Bool) → NB α) → NB α
  | [], k => k []
  | a :: as, k => HB.coins a >>= fun c => bindCoins as fun cs => k (c :: cs)

/-- A bit string cut into blocks of the sizes `as`. -/
def chunksOf : List ℕ → List Bool → List (List Bool)
  | [], _ => []
  | a :: as, cs => cs.take a :: chunksOf as (cs.drop a)

theorem run_HB_coins_bind {α : Type} (n : ℕ) (f : List Bool → NB α) :
    (HB.coins n >>= f).run = (Samplers.coins n).bind fun c => (f c).run := by
  rw [SigabaNeo.Examples.Regev.Red.runB_bind]
  show ((ProbComp.eval (Program.coins n)).bind fun x => PMF.pure (some x)).bind _ = _
  rw [eval_coins', PMF.bind_bind]
  simp [PMF.pure_bind]

theorem run_bindCoins {α : Type} (R : List (List Bool) → α) :
    ∀ (as : List ℕ) (k : List (List Bool) → NB α), (∀ l, k l = pure (R l)) →
      (bindCoins as k).run = (Samplers.coins as.sum).map fun cs => some (R (chunksOf as cs))
  | [], k, hk => by
    simp only [bindCoins, hk, List.sum_nil, chunksOf]
    show PMF.pure (some (R [])) = _
    exact (PMF.map_const (Samplers.coins 0) (some (R []))).symm
  | a :: as, k, hk => by
    simp only [bindCoins, List.sum_cons]
    rw [run_HB_coins_bind]
    have := Hide.coins_split a as.sum fun c rest => some (R (c :: chunksOf as rest))
    simp only [chunksOf]
    rw [this]
    refine congrArg _ (funext fun c => ?_)
    exact run_bindCoins (fun l => R (c :: l)) as (fun l => k (c :: l)) (fun l => hk _)

/-- **Eight draws of coins.** -/
theorem run_coins8 {α : Type} (a1 a2 a3 a4 a5 a6 a7 a8 : ℕ)
    (R : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → α)
    (m : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → NB α)
    (hm : ∀ c1 c2 c3 c4 c5 c6 c7 c8, m c1 c2 c3 c4 c5 c6 c7 c8 = pure (R c1 c2 c3 c4 c5 c6 c7 c8)) :
    (HB.coins a1 >>= fun c1 => HB.coins a2 >>= fun c2 => HB.coins a3 >>= fun c3 =>
      HB.coins a4 >>= fun c4 => HB.coins a5 >>= fun c5 => HB.coins a6 >>= fun c6 =>
      HB.coins a7 >>= fun c7 => HB.coins a8 >>= fun c8 => m c1 c2 c3 c4 c5 c6 c7 c8).run =
      (BitString.uniformList (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8)).map fun cs =>
        some (R (cs.take a1) ((cs.drop a1).take a2) ((cs.drop (a1 + a2)).take a3)
          ((cs.drop (a1 + a2 + a3)).take a4) ((cs.drop (a1 + a2 + a3 + a4)).take a5)
          ((cs.drop (a1 + a2 + a3 + a4 + a5)).take a6)
          ((cs.drop (a1 + a2 + a3 + a4 + a5 + a6)).take a7)
          (cs.drop (a1 + a2 + a3 + a4 + a5 + a6 + a7))) := by
  let g : List (List Bool) → List Bool := fun l => l.getD 0 []
  let R' : List (List Bool) → α := fun l =>
    R (l.getD 0 []) (l.getD 1 []) (l.getD 2 []) (l.getD 3 []) (l.getD 4 []) (l.getD 5 [])
      (l.getD 6 []) (l.getD 7 [])
  let k : List (List Bool) → NB α := fun l =>
    m (l.getD 0 []) (l.getD 1 []) (l.getD 2 []) (l.getD 3 []) (l.getD 4 []) (l.getD 5 [])
      (l.getD 6 []) (l.getD 7 [])
  have h := run_bindCoins R' [a1, a2, a3, a4, a5, a6, a7, a8] k (fun l => hm _ _ _ _ _ _ _ _)
  have hs : [a1, a2, a3, a4, a5, a6, a7, a8].sum = a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by
    simp only [List.sum_cons, List.sum_nil]; omega
  rw [hs] at h
  refine h.trans ?_
  show PMF.bind _ _ = PMF.bind _ _
  refine SigabaNeo.Examples.Regev.Red.pmf_bind_congr _ fun cs hcs => ?_
  have hl := Cslib.BitString.length_of_mem_support_uniformList hcs
  simp only [Function.comp_apply, chunksOf, R', List.getD_cons_zero, List.getD_cons_succ,
    List.drop_drop]
  have e8 : (cs.drop (a1 + a2 + a3 + a4 + a5 + a6 + a7)).take a8 =
      cs.drop (a1 + a2 + a3 + a4 + a5 + a6 + a7) :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  simp only [Nat.add_assoc] at e8 ⊢
  rw [e8]

/-! ### The number of selection coins -/

theorem length_prodL' {α β : Type} (l₁ : List α) (l₂ : List β) :
    (prodL l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodL]
  | cons a l ih =>
    simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih]; simp; ring

theorem length_fins'' (n : ℕ) : (fins n).length = n := by simp [fins]

/-- **The selection coins, block by block** (the blocks of the samplers of `sel`). -/
theorem selN_eq (D : Dims) (κ f : ℕ) :
    selN D κ f = BC D * D.N * D.K + J2 D * C2 D * D.N * D.K + 1 * D.N * D.K +
      D.b * CD D * D.N * f + κ * C2 D * D.N * f + κ * CD D * D.N * f + C2 D * D.N * f +
      nP D κ * D.mb := by
  have hj : (jhs D).length = 2 * D.b := by
    simp only [jhs, List.length_flatMap, List.length_map, length_fins'']
    simp; ring
  have hd : (digs D).length = 2 * D.K * (2 * D.K) := by
    unfold digs
    rw [List.length_map, length_prodL', length_prodL', length_cols, length_fins'', length_fins'',
      setting_τ]
  have he : (eautL D).length = D.b * (2 * D.K * (2 * D.K) * (2 * D.K)) := by
    unfold eautL
    rw [length_prodL', length_prodL', hd, length_cols, length_fins'', setting_τ, setting_b]
  have hi : (einL D κ).length = κ * (2 * D.K) := by
    unfold einL
    rw [length_prodL', length_cols, length_fins'', setting_τ]
  have hdi : (edinL D κ).length = κ * (2 * D.K * (2 * D.K) * (2 * D.K)) := by
    unfold edinL
    rw [length_prodL', length_prodL', hd, length_cols, length_fins'', setting_τ]
  have hp : (prL D κ).length = nP D κ := by
    unfold prL
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      List.length_map, List.length_map, List.length_map, hi, hdi, he, length_cols, setting_τ]
    simp only [nP, oAu, oIn, oR0, C2, CD]
    ring
  have hh : (hcoords D).length = J2 D * C2 D := by
    unfold hcoords
    rw [length_prodL', hj, length_cols, setting_τ]
  have hb : (bcols D).length = BC D := by
    simp only [bcols, length_bcolsOf, setting_τ, BC]
  unfold selN offZ offE0 offEd offEi offEa offD offH rb
  rw [hp, hh, he, hi, hdi, length_cols, hb, setting_τ]
  simp only [CD, C2]
  ring

end AdvancedEncryption.ExpLUT.Red.Oracle

end
