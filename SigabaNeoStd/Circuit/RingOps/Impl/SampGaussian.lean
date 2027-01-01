import SigabaNeoStd.Circuit.RingOps.Gaussian
import SigabaNeoStd.Circuit.RingOps.Impl.SampCommon
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.MachineTime

/-!
# `SampleGaussian` on column primitives

`SampleGaussian⟨n, N, K, X⟩` draws `n N tapeBits X` coins and writes the `n N` coefficients
`Dyadic.readTape X (block) mod (2^K − 1)` in words of `K` bits. The machine runs on forty tapes.
It writes the unary templates of its loops, draws the coins, and reads every coefficient front
to back: `8 X²` attempts, each a sign, a magnitude of `X² + 2X` bits reduced by Horner's rule
modulo `q = 2^K − 1`, and `X` exponential tests of `4X` triples of words of `2X` bits against the
leading magnitude bits and the preceding rank. The first accepted attempt, negated on a set
sign, is kept; no accepted attempt gives zero. Every loop runs its full count on every tape, so
the time does not depend on the coins: `Θ((n N (tapeBits X + K))²)` steps. With `n N = 0`, or
`K = X = 0`, it halts in `O(1)` steps without coins; with `K = 0 < X` it still draws the coins
and takes `Θ((n N tapeBits X)²)` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.ComponentMachines.Gaussian
open SigabaNeo.Lattices.Trapdoor.MP12

/-- The cost `(n N (tapeBits X + K))²`. -/
def gaussCost : Size :=
  .mul (.mul (.mul "n" "N") (.add (gaussianBits "X") "K"))
    (.mul (.mul "n" "N") (.add (gaussianBits "X") "K"))

theorem gauss_value (K X : ℕ) (c : List Bool) (hK : K ≠ 0) :
    gaussN K X c = (gaussCoef K X c).val % 2 ^ K := by
  have h1 := Nat.one_lt_two_pow hK
  haveI : NeZero (modQ K) := ⟨by change 2 ^ K - 1 ≠ 0; omega⟩
  have hv : (gaussCoef K X c).val < 2 ^ K - 1 := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The meaning of a coefficient sampler with output port `x : n N × K`, on forty tapes. -/
theorem cut_outputStore40 (component : Component)
    (hout : component.outputs = [pt "x" (.mul "n" "N") "K"]) (n N K X : ℕ)
    (hK : component.env [n, N, K, X] "K" = K) (y : List ℕ) (a b c d : List Bool) :
    ComponentMachines.cut 4 (component.outputStore 40 [n, N, K, X] [y]) =
      ComponentMachines.cut 4
        (ofList [a, b, c, d, y.flatMap (Component.bitsBE K)] : Fin 40 → List Bool) := by
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · have : ∀ j : ℕ, 4 ≤ j →
        ([[], [], [], [], y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] =
        ([a, b, c, d, y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] := by
      intro j hj
      match j, hj with
      | 4, _ => rfl
      | j + 5, _ => simp
    rw [ofList_apply, ← this _ h]
    simp [Component.outputStore, Component.words, hout, pt, Size.eval, hK]
  · rfl

/-- An empty output word, on forty tapes. -/
theorem cut_outputStore_nil40 (component : Component)
    (hout : component.outputs = [pt "x" (.mul "n" "N") "K"]) (n N K X : ℕ)
    (hK : component.env [n, N, K, X] "K" = K) (y : List ℕ)
    (hy : y.flatMap (Component.bitsBE K) = []) :
    ComponentMachines.cut 4 (component.outputStore 40 [n, N, K, X] [y]) =
      ComponentMachines.cut 4 (T0G n N K X) := by
  rw [cut_outputStore40 component hout n N K X hK y (Wb n) (Wb N) (Wb K) (Wb X), hy]
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · simp only [ofList_apply, T0G]
    match i, h with
    | ⟨4, _⟩, _ => rfl
    | ⟨j + 5, _⟩, _ => simp
  · rfl

/-- **`SampleGaussian`**: the tape reader of the finite scalar Gaussian per coefficient,
`Θ((n N (tapeBits X + K))²)` steps. -/
noncomputable def SampleGaussian.tm : Impl SampleGaussian where
  label := "tm"
  cost := gaussCost
  steps := sampSteps SampleGaussian preG 11 postG mSG
  size := (toComponent (sampMachine preG 11 10 postG)).descLen
  shaped := SampleGaussian.shaped
  machine := by
    have ht : SampleGaussian.requiredTapes ≤ 40 := by
      simp [Component.requiredTapes, SampleGaussian]
    refine ⟨_, implements_gauss SampleGaussian rfl rfl (fun _ _ _ _ => le_of_eq rfl) ?_ ?_,
      ht, le_rfl⟩
    · intro n N K X l l' _ _ hK0 hl
      show _ = ComponentMachines.cut 4 (SampleGaussian.outputStore 40 [n, N, K, X]
        [sampleCoefs N K n (Dyadic.tapeBits X) (gaussCoef K X) (l ++ l')])
      rw [cut_outputStore40 SampleGaussian rfl n N K X rfl _ (Wb n) (Wb N) (Wb K) (Wb X),
        ← outs_eq_sampleCoefs n N K (Dyadic.tapeBits X) (gaussCoef K X) (gaussN K X) l l' hl
          (fun c _ => gauss_value K X c hK0)]
    · intro n N K X cs h
      show ComponentMachines.cut 4 (SampleGaussian.outputStore 40 [n, N, K, X]
        [sampleCoefs N K n (Dyadic.tapeBits X) (gaussCoef K X) cs]) = _
      exact cut_outputStore_nil40 SampleGaussian rfl n N K X rfl _
        (sampleCoefs_nil _ _ _ _ _ _ h)
  tight := tight_gauss SampleGaussian rfl rfl gaussCost (fun _ _ _ _ => rfl)

end SigabaNeo.Circuit.RingOps
