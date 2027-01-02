import SigabaNeoStd.Circuit.RingOps.Impl.LutRunS

/-!
# The run of the whole `LutCoefs` program

`run_prog`: from the input words, for `N, K ≥ 1`, the program leaves the word of the meaning on
tape `4` and blanks on every tape from `5` on.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.Lattices

set_option maxHeartbeats 1000000 in
theorem run_fin (X : Tape.Store 68) :
    run fin X = fun i => if i.val = 4 then X tQ else if 5 ≤ i.val then [] else X i := by
  simp only [fin, List.ofFn_succ, List.ofFn_zero, run_seqs_cons, run_seqs_nil, run_copy,
    run_clear]
  funext t'
  fin_cases t' <;> simp [Function.update_apply]

theorem eE_val {N md : ℕ} (x : List Bool) :
    eE N (decide (md ≠ 0)) x = LutMath.lutE md (bitsVal x) % (2 * N) := by
  unfold eE LutMath.lutE
  rw [eV_eq]
  by_cases h : md = 0 <;> simp [h]

theorem cast_aE_val {K r md : ℕ} (x : List Bool) :
    ((aE K r (decide (md ≠ 0)) x : ℕ) : ZMod (2 ^ K - 1)) = 2 ^ r * LutMath.lutA K md (bitsVal x) := by
  unfold aE LutMath.lutA
  rw [cast_dblN]
  by_cases h : md = 0
  · simp [h]
  · simp [h, cast_aV]

theorem bitsVal_chunk {E : ℕ} {L : List ℕ} (hL : ∀ v ∈ L, v < 2 ^ E) (i : ℕ) :
    bitsVal (chunk E (L.flatMap (Component.bitsBE E)) i) = L.getD i 0 := by
  unfold chunk
  rcases Nat.lt_or_ge i L.length with h | h
  · rw [Pointwise.drop_take_flatMap E L i h, bitsVal_bitsBE_of_lt']
    rw [List.getD_eq_getElem _ _ h]; exact hL _ (List.getElem_mem h)
  · have hl : (L.flatMap (Component.bitsBE E)).length = L.length * E :=
      by simp [List.length_flatMap, Nat.mul_comm]
    rw [List.drop_eq_nil_of_le (by rw [hl]; exact Nat.mul_le_mul_right _ h)]
    rw [List.getD_eq_default _ _ h]; simp [bitsVal]

theorem hd_bitsBE_one {md : ℕ} (hmd : md < 2) : hd (Component.bitsBE 1 md) = decide (md ≠ 0) := by
  interval_cases md <;> rfl

/-- The output word of `LutCoefs`. -/
noncomputable def outWord (N K b md : ℕ) (L : List ℕ) : List Bool :=
  (rlist N K (2 ^ b) fun j => if md = 0 then lutc N K b (fun i => (monoX N : RR N K) ^ L.getD i 0) j
    else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j).flatMap (Component.bitsBE K)

set_option maxHeartbeats 4000000 in
theorem run_prog (s : Tape.Store 68) {N K b E md : ℕ} {L : List ℕ} (hN : 0 < N) (hK : 0 < K)
    (h0 : s pN = Component.bitsBE (Nat.size N) N) (h1 : s pK = Component.bitsBE (Nat.size K) K)
    (h2 : s pb = Component.bitsBE (Nat.size b) b) (h3 : s pE = Component.bitsBE (Nat.size E) E)
    (hL : s tL = L.flatMap (Component.bitsBE E)) (hLl : L.length = 2 ^ b) (hLv : ∀ v ∈ L, v < 2 ^ E)
    (hMd : s tMd = Component.bitsBE 1 md) (hmd : md < 2) (hz : ∀ i : Fin 68, 6 ≤ i.val → s i = []) :
    ∀ i : Fin 68, 4 ≤ i.val → run prog s i = if i.val = 4 then outWord N K b md L else [] := by
  have hlt : 2 * N < 2 ^ (Nat.size N + 1) := by
    have := Nat.lt_size_self N
    have e : 2 ^ (Nat.size N + 1) = 2 * 2 ^ Nat.size N := by ring
    omega
  have hLlen : (s tL).length = 2 ^ b * E := by
    rw [hL]; simp [List.length_flatMap, hLl, Nat.mul_comm]
  have hmd' := hd_bitsBE_one hmd
  simp only [prog, setup, run_seqs_cons, run_seqs_nil]
  rw [run_setU s h0 h1 h2 h3 (hz tRem (by decide)) (hz tUc (by decide)) (hz tUt (by decide)) (hz tUN (by decide)) (hz tUK (by decide)) (hz tUb (by decide)) (hz tUE (by decide)) (hz tUW (by decide)) (hz tU2N (by decide)) (hz tUD (by decide)) (hz tM2 (by decide)) (hz tCl (by decide)) (hz tYd (by decide)) (hz tDw (by decide)) (hz tWb (by decide))]
  rw [run_setW _ (N := N) (K := K) (b := b) (by simp [h0]) (by simp) (by simp) (by simp) (by simp)]
  rw [run_setZ _ (N := N) (K := K) (W := 2 ^ b) (w := Nat.size N + 2) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp [hz tS1 (by decide)]) (by simp [hz tS2 (by decide)])
    (by simp [hz tQz (by decide)]) (by simp [hz tTE (by decide)]) (by simp [hz tTA (by decide)])
    (by simp)]
  rw [run_table _ (n := Nat.size N + 1) (N := N) (K := K) (E := E) (r := K - b) (W := 2 ^ b)
    hN hK hlt (by simp) (by simp [hz tCe (by decide)]) (by simp) (by simp [hLlen])
    (by simp [hz tCb (by decide)]) (by simp) (by simp) (by simp)
    (by simp [hz tBt (by decide)]) (by simp) (by simp [hz tDs (by decide)]) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [hz tFx (by decide)]) (by simp) (by simp)]
  rw [run_clear, run_clear]
  rw [run_mainLoop _ (n := Nat.size N + 1) (N := N) (K := K) (W := 2 ^ b) (d := 2 * N / 2 ^ b)
    (es := fun i => eE N (decide (md ≠ 0)) (chunk E (L.flatMap (Component.bitsBE E)) i))
    (as := fun i => aE K (K - b) (decide (md ≠ 0)) (chunk E (L.flatMap (Component.bitsBE E)) i))
    hN hlt (fun i => eE_lt hN _ _) (fun i => aE_lt hK _ _)
    (by simp [tabG, hz tCj (by decide)]) (by simp [tabG]) (by simp [tabG, hz tCt (by decide)])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG, bitsBE_zero])
    (by simp [tabG]) (by simp [tabG, hz tCi (by decide)]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG]) (by simp [tabG, hL, hMd, hmd']) (by simp [tabG, hL, hMd, hmd'])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG, hz tDs (by decide)])
    (by simp [tabG, hz tDp (by decide)]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG]) (by simp [tabG, hz tC2 (by decide)]) (by simp [tabG, hz tZ (by decide)])
    (by simp [tabG]) (by simp [tabG]) (by simp [tabG]) (by simp [tabG])
    (by simp [tabG, hz tFx (by decide)])]
  rw [run_fin]
  intro i hi
  have hes : (fun i => eE N (decide (md ≠ 0)) (chunk E (L.flatMap (Component.bitsBE E)) i)) =
      fun i => LutMath.lutE md (L.getD i 0) % (2 * N) := by
    funext i; rw [eE_val, bitsVal_chunk hLv]
  have hasv : ∀ i, ((aE K (K - b) (decide (md ≠ 0)) (chunk E (L.flatMap (Component.bitsBE E)) i) : ℕ) :
      ZMod (2 ^ K - 1)) = (2 : ZMod (modQ K)) ^ (K - b) * LutMath.lutA K md (L.getD i 0) := by
    intro i; rw [cast_aE_val, bitsVal_chunk hLv]
  have key := allOuts_eq (N := N) (K := K) (b := b) (md := md) (L := L) hN hK
    (fun i => aE_lt hK _ _) hasv
  rw [← hes] at key
  by_cases h4 : i.val = 4
  · have : i = tL := Fin.ext h4
    subst this
    simp only [if_pos rfl, outWord]
    rw [← key]
    simp [mG, tabG]
  · have h5 : 5 ≤ i.val := by omega
    simp only [h4, h5, if_false, if_true]

end SigabaNeo.Circuit.RingOps.LutTM
