import SigabaNeoStd.Circuit.RingOps.Component
import SigabaNeoStd.Machines.ComponentMachine.Sampler.Horner
import SigabaNeoStd.Machines.ComponentMachine.Sampler.Samp

/-!
# Common facts for the sampler machines

The coefficient blocks of `sampleCoefs` against the blocks the sampler machines read
(`SigabaNeo.ComponentMachines.Sampler.outs`), the big-endian value of a block against `bitsVal`, and
the output store of a sampler with one output port of `n N` words of `K` bits.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-- **The coefficients the machine writes are those of `sampleCoefs`.** -/
theorem outs_eq_sampleCoefs (n N K Y : ℕ) (g : List Bool → ZMod (modQ K))
    (fv : List Bool → ℕ) (l l' : List Bool) (hl : l.length = n * N * Y)
    (hg : ∀ c : List Bool, c.length = Y → fv c = (g c).val % 2 ^ K) :
    outs K Y l fv (n * N) = (sampleCoefs N K n Y g (l ++ l')).flatMap (Component.bitsBE K) := by
  rw [outs, sampleCoefs, List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  have hb : Y * i + Y ≤ l.length := by
    rw [hl]
    have : Y * i + Y = Y * (i + 1) := by ring
    rw [this, Nat.mul_comm (n * N)]
    exact Nat.mul_le_mul_left _ hi
  rw [CoinBlocks.block_append _ _ _ _ hb, hg]
  simp only [List.length_take, List.length_drop]
  have : i * Y + Y ≤ l.length := by rw [Nat.mul_comm]; exact hb
  omega

/-- The meaning of a coefficient sampler with output port `x : n N × K`. -/
theorem cut_outputStore (component : Component) (hout : component.outputs = [pt "x" (.mul "n" "N") "K"])
    (n N K X : ℕ) (hK : component.env [n, N, K, X] "K" = K) (y : List ℕ) (a b c d : List Bool) :
    ComponentMachines.cut 4 (component.outputStore 20 [n, N, K, X] [y]) =
      ComponentMachines.cut 4 (ofList [a, b, c, d, y.flatMap (Component.bitsBE K)] : Fin 20 → List Bool) := by
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · have : ∀ j : ℕ, 4 ≤ j → ([[], [], [], [], y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] =
        ([a, b, c, d, y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] := by
      intro j hj
      match j, hj with
      | 4, _ => rfl
      | j + 5, _ => simp
    rw [ofList_apply, ← this _ h]
    simp [Component.outputStore, Component.words, hout, pt, Size.eval, hK]
  · rfl

/-- An empty output word. -/
theorem cut_outputStore_nil (component : Component) (hout : component.outputs = [pt "x" (.mul "n" "N") "K"])
    (n N K X : ℕ) (hK : component.env [n, N, K, X] "K" = K) (y : List ℕ)
    (hy : y.flatMap (Component.bitsBE K) = []) :
    ComponentMachines.cut 4 (component.outputStore 20 [n, N, K, X] [y]) = ComponentMachines.cut 4 (T0 n N K X) := by
  rw [cut_outputStore component hout n N K X hK y (Wb n) (Wb N) (Wb K) (Wb X), hy]
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · simp only [ofList_apply, T0]
    match i, h with
    | ⟨4, _⟩, _ => rfl
    | ⟨j + 5, _⟩, _ => simp
  · rfl

/-- The coefficients of `sampleCoefs` write nothing when `n N = 0` or `K = 0`. -/
theorem sampleCoefs_nil (n N K c : ℕ) (g : List Bool → ZMod (modQ K)) (cs : List Bool)
    (h : n * N = 0 ∨ K = 0) : (sampleCoefs N K n c g cs).flatMap (Component.bitsBE K) = [] := by
  rcases h with h | h
  · simp [sampleCoefs, h]
  · subst h; simp [Component.bitsBE]

/-- **A coefficient sampler with four parameters `n N K X`**, `Y X` coins per coefficient, from
an inner program computing one coefficient and an extra program finishing the templates:
`Θ((n N (Y X + K))²)` steps. -/
noncomputable def sampImpl4 (component : Component) (hshape : component.OutputsShaped) (hin : component.inputs = []) (hp : component.params.length = 4)
    (hout : component.outputs = [pt "x" (.mul "n" "N") "K"])
    (hK : ∀ n N K X, component.env [n, N, K, X] "K" = K)
    (inner extra : Prog 20) (Y : ℕ → ℕ) (Hw : ℕ → ℕ → List Bool) (f : ℕ → ℕ → List Bool → ℕ)
    (Rin : ℕ → ℕ → ℕ → ℕ) (g : (K : ℕ) → ℕ → List Bool → ZMod (modQ K)) (Ce : ℕ)
    (cost : Size)
    (hng : inner.NoGrow) (hobl : inner.Obl) (hwf : inner.WF) (hp5 : inner.Preserves 5)
    (hewf : extra.WF) (hecf : extra.CoinFree)
    (hspec : ∀ K X, K ≠ 0 → InnerSpec inner X (Y X) K (Hw K X) (f K X) (Rin K X))
    (hextra : ∀ n N K X, n ≠ 0 → N ≠ 0 → K ≠ 0 →
      run extra (Sp n N K X) = SpH n N K X (Y X) (Hw K X))
    (hY : ∀ X, X ≤ Y X ∧ Y X ≤ 2 * X) (hH : ∀ K X, (Hw K X).length ≤ K + 1)
    (hext : ∀ n N K X, n ≠ 0 → N ≠ 0 → K ≠ 0 →
      exactTime extra (Sp n N K X) ≤ Ce * (Lp n N K X + 1) * (Lp n N K X + 1))
    (hcost : ∀ n N K X,
      cost.eval 0 (component.env [n, N, K, X]) = n * N * (Y X + K) * (n * N * (Y X + K)))
    (hrand : ∀ n N K X, component.randAt [n, N, K, X] = n * N * Y X)
    (hmean : ∀ n N K X cs, component.meaning [n, N, K, X] [] cs = [sampleCoefs N K n (Y X) (g K X) cs])
    (hg : ∀ K X c, K ≠ 0 → c.length = Y X → f K X c = (g K X c).val % 2 ^ K) : Impl component where
  label := "tm"
  cost := cost
  steps := sampSteps component (preS extra) 11 (postS inner) (mS extra)
  size := (toComponent (sampMachine (preS extra) 11 10 (postS inner))).descLen
  shaped := hshape
  machine := by
    have ht : component.requiredTapes ≤ 20 := by simp [Component.requiredTapes, hp, hin, hout]
    refine ⟨_, implements_samp4 (extra := extra) (inner := inner) Y Hw f Rin component hin hp hng hobl
      hwf hp5 hewf hecf hspec hextra ?_ ?_ ?_, ht, le_rfl⟩
    · intro n N K X _ _
      rw [hrand]
      refine ⟨fun _ => le_rfl, fun _ => Nat.mul_le_mul_left _ (hY X).1⟩
    · intro n N K X l l' _ _ hK0 hl
      rw [hmean, cut_outputStore component hout n N K X (hK n N K X) _ (Wb n) (Wb N) (Wb K) (Wb X),
        ← outs_eq_sampleCoefs n N K (Y X) (g K X) (f K X) l l' hl (fun c hc => hg K X c hK0 hc)]
    · intro n N K X cs h
      rw [hmean]
      exact cut_outputStore_nil component hout n N K X (hK n N K X) _ (sampleCoefs_nil _ _ _ _ _ _ h)
  tight := tight_samp4 (extra := extra) (inner := inner) Y Hw f Rin component hin hp cost Ce hspec hextra
    hY hH hext hcost

end SigabaNeo.Circuit.RingOps
