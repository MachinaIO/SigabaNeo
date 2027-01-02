import SigabaNeoStd.Circuit.RingOps.Encoding
import SigabaNeoStd.Encode.ListIndex

/-! # Rows of samples from consecutive fixed-length coin blocks -/

namespace SigabaNeo.Circuit.RingOps

open Cslib SigabaNeo.Encode SigabaNeo.CoinBlocks SigabaNeo.Lattices

theorem sampleCoefs_eq (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    sampleCoefs N K n c f cs =
      rlist N K n (fun r => RingSampler.ringOf N (modQ K) c f (block (N * c) cs r)) := by
  induction n with
  | zero => simp [sampleCoefs, rlist]
  | succ n ih =>
    simp only [sampleCoefs] at ih ⊢
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, rlist_add]
    congr 1
    simp only [rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_zero, rcoefs, List.map_map]
    rw [← ofFn_eq_range]
    congr 1
    funext j
    simp only [Function.comp_apply, RingSampler.ringOf, Negacyclic.coeffs_ofCoeffs]
    rw [block_block c N cs n j j.isLt, Nat.mul_comm n N]

theorem meaning_SampleU (N K n : ℕ) (cs : List Bool) :
    SampleU.meaning [n, N, K] [] cs =
      [rlist N K n fun r => RingSampler.ringOf N (modQ K) K (uCoef K) (block (N * K) cs r)] :=
  congrArg (fun l => [l]) (sampleCoefs_eq N K n K (uCoef K) cs)

theorem meaning_SampleCBD (N K n η : ℕ) (cs : List Bool) :
    SampleCBD.meaning [n, N, K, η] [] cs =
      [rlist N K n fun r => RingSampler.ringOf N (modQ K) (η + η) (cbdCoef K η)
        (block (N * (η + η)) cs r)] := by
  show [sampleCoefs N K n (2 * η) (cbdCoef K η) cs] = _
  rw [two_mul]
  exact congrArg (fun l => [l]) (sampleCoefs_eq N K n _ (cbdCoef K η) cs)

theorem meaning_SampleFlood (N K n B : ℕ) (cs : List Bool) :
    SampleFlood.meaning [n, N, K, B] [] cs =
      [rlist N K n fun r => RingSampler.ringOf N (modQ K) B (floodCoef K B) (block (N * B) cs r)] :=
  congrArg (fun l => [l]) (sampleCoefs_eq N K n B (floodCoef K B) cs)

theorem randAt_CBD (n N K η : ℕ) : SampleCBD.randAt [n, N, K, η] = n * N * (2 * η) := rfl

theorem randAt_Flood (n N K B : ℕ) : SampleFlood.randAt [n, N, K, B] = n * N * B := rfl

end SigabaNeo.Circuit.RingOps
