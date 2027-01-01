import SigabaNeoStd.Circuit.RingOps.Impl.RingAutBound

/-!
# `Aut` on column primitives: the stages of the main branch and its steps
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

section Stages

variable (n N K W j neg : ℕ) (X : List Bool)

/-- `g mod 2N`. -/
def sG : ℕ := gGen N W % (2 * N)

def sT1 : Tape.Store 59 := Function.update (Function.update (Function.update
  (stT n N K W j neg X) 30 (rep K)) 31 (rep N)) 32 (rep (2 * N))

def sT2 : Tape.Store 59 := Function.update (sT1 n N K W j neg X) 14 (bw (Nat.size N + 3) (sG N W))

def sT3 : Tape.Store 59 :=
  Function.update (sT2 n N K W j neg X) 16 (bw (Nat.size N + 3) (dOf N W j neg))

def sT4 : Tape.Store 59 := Function.update (sT3 n N K W j neg X) 36 (rep (dOf N W j neg))

def sT5 : Tape.Store 59 := Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (sT4 n N K W j neg X) 37 (rep (N * K) false)) 41
    (rep (N * K) false)) 42 (rep (N * K) false)) 39 (rep (N * K) false)) 40 X) 44
      (rep X.length false)

def sT6 : Tape.Store 59 := Function.update (sT5 n N K W j neg X) 38 (rep K ++ rep (N * K - K) false)

def sT7 : Tape.Store 59 := Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (sT6 n N K W j neg X) 55 (lowM K)) 54 (topM K)) 56 (oneM K))
    51 (wide K 0)) 52 (wide K 0)) 53 (wide K 0)

def sT8 : Tape.Store 59 := Function.update (sT7 n N K W j neg X) 44 (resL N K (dOf N W j neg) X n)

end Stages

section Runs

variable {n N K W j neg : ℕ} {X : List Bool}

theorem run_sT1 : run setU (stT n N K W j neg X) = sT1 n N K W j neg X :=
  run_setU _ (N := N) (K := K) (by simp [stT, store0]) (by simp [stT, store0])
    (by simp [stT]) (by simp [stT, store0]) (by simp [stT, store0])
    (by simp [stT, store0]) (by simp [stT, store0]) (by simp [stT, store0])
    (by simp [stT, store0])

theorem run_sT2 (hN : 1 ≤ N) : run setG (sT1 n N K W j neg X) = sT2 n N K W j neg X :=
  run_setG _ (N := N) (W := W) hN (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT]) (by simp [sT1, stT]) (by simp [sT1]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])

theorem run_sT3 (hN : 1 ≤ N) : run expo (sT2 n N K W j neg X) = sT3 n N K W j neg X := by
  rw [run_expo _ (w := Nat.size N + 2) (E := eW W j neg) (G := sG N W) (two_mul_lt_size2 N) (by omega)
    (Nat.mod_lt _ (by omega)) (by simp [sT2, sT1, stT]) (by simp [sT2, sT1, stT]) (by simp [sT2])
    (by simp [sT2, sT1, stT]) (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by simp [sT2, sT1, stT, store0]), bitsVal_eW]
  rfl

theorem dOf_lt (hN : 1 ≤ N) : dOf N W j neg < 2 * N := Nat.mod_lt _ (by omega)

theorem run_sT4 (hN : 1 ≤ N) : run setD (sT3 n N K W j neg X) = sT4 n N K W j neg X := by
  rw [run_setD _ (by simp [sT3, sT2, sT1, stT, store0]) (by simp [sT3, sT2, sT1, stT, store0])
    (by simp [sT3, sT2, sT1, stT, store0]) (by simp [sT3, sT2, sT1, stT, store0])]
  rw [show (sT3 n N K W j neg X) 16 = bw (Nat.size N + 3) (dOf N W j neg) by simp [sT3],
    bitsVal_bw (by
      have := two_mul_lt_size3 N
      have := dOf_lt (W := W) (j := j) (neg := neg) hN
      omega)]
  rfl

theorem run_sT5 : run setZ (sT4 n N K W j neg X) = sT5 n N K W j neg X :=
  run_setZ _ (N := N) (K := K) (X := X) (by simp [sT4, sT3, sT2, sT1, stT, store0])
    (by simp [sT4, sT3, sT2, sT1]) (by simp [sT4, sT3, sT2, sT1])
    (by simp [sT4, sT3, sT2, sT1, stT, store0]) (by simp [sT4, sT3, sT2, sT1, stT, store0])
    (by simp [sT4, sT3, sT2, sT1, stT, store0])

theorem run_sT6 (hN : 1 ≤ N) : run setM (sT5 n N K W j neg X) = sT6 n N K W j neg X :=
  run_setM _ (N := N) (K := K) hN (by simp [sT5]) (by simp [sT5, sT4, sT3, sT2, sT1])

theorem run_sT7 : run setK (sT6 n N K W j neg X) = sT7 n N K W j neg X :=
  run_setK _ (K := K) (by simp [sT6, sT5, sT4, sT3, sT2, sT1])

theorem inv_sT7 (hN : 1 ≤ N) :
    Inv (sT7 n N K W j neg X) N K (sG N W) (dOf N W j neg) (eW W j neg) := by
  constructor <;> first | omega | (simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]; done) |
    skip
  · exact Nat.mod_lt _ (by omega)
  · rw [bitsVal_eW]; rfl

theorem run_sT8 (hN : 1 ≤ N) (hX : X.length = n * (N * K)) :
    run (cloop 11 10 body) (sT7 n N K W j neg X) = sT8 n N K W j neg X :=
  run_nloop _ (inv_sT7 hN) hX (by simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT])
    (by simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]) (by simp [sT7, sT6, sT5])
    (by simp [sT7, sT6, sT5, hX])

end Runs

/-! ### Word lengths -/

/-- A bound on every word of the main branch. -/
def Lb (n N K W j neg : ℕ) : ℕ :=
  n * (N * K) + n + 4 * N + K + Nat.size n + Nat.size N + Nat.size K + Nat.size W + Nat.size j +
    Nat.size neg + 8

theorem getD_len_le {l : List (List Bool)} {S : ℕ} (h : ∀ v ∈ l, v.length ≤ S) (i : ℕ) :
    (l.getD i []).length ≤ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hh : l[i]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hh)

theorem maxLen_store0 (n N K W j neg : ℕ) (X : List Bool) :
    maxLen (store0 n N K W j neg X) ≤ Nat.size n + Nat.size N + Nat.size K + Nat.size W +
      Nat.size j + Nat.size neg + X.length := by
  refine (maxLen_le_iff _ _).mpr fun i => getD_len_le (fun v hv => ?_) _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Component.length_bitsBE] <;> omega

section Lens

variable {n N K W j neg : ℕ} {X : List Bool}

theorem maxLen_store0_Lb (hX : X.length = n * (N * K)) :
    maxLen (store0 n N K W j neg X) ≤ Lb n N K W j neg := by
  have := maxLen_store0 n N K W j neg X; unfold Lb; omega

theorem size_le' (v : ℕ) : Nat.size v ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self

theorem maxLen_sT (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    maxLen (stT n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT1 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT2 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT3 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT4 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT5 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT6 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT7 n N K W j neg X) ≤ Lb n N K W j neg ∧
    maxLen (sT8 n N K W j neg X) ≤ Lb n N K W j neg := by
  have h0 := maxLen_store0_Lb (W := W) (j := j) (neg := neg) hX
  have hd := dOf_lt (W := W) (j := j) (neg := neg) hN
  have hNK : N * K ≤ n * (N * K) := Nat.le_mul_of_pos_left _ hn
  have hK1 : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
  have hsN := size_le' N
  have hl : (resL N K (dOf N W j neg) X n).length = n * (N * K) := length_resL _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [sT8, sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT]
    repeat' (with_reducible apply maxLen_update_le)
    all_goals first
      | (with_reducible exact h0)
      | (simp [lowM, topM, oneM, wide, Component.length_bitsBE, hl, hX]; unfold Lb; omega)

end Lens

/-! ### The steps of the main branch -/

section Steps

variable {n N K W j neg : ℕ} {X : List Bool}

theorem eT_pK1 (hN : 1 ≤ N) (hX : X.length = n * (N * K)) :
    exactTime pK1 (stT n N K W j neg X) = exactTime setU (stT n N K W j neg X) +
      exactTime setG (sT1 n N K W j neg X) + exactTime expo (sT2 n N K W j neg X) +
      exactTime setD (sT3 n N K W j neg X) + exactTime setZ (sT4 n N K W j neg X) +
      exactTime setM (sT5 n N K W j neg X) + exactTime setK (sT6 n N K W j neg X) +
      exactTime (cloop 11 10 body) (sT7 n N K W j neg X) + exactTime fin (sT8 n N K W j neg X) := by
  simp only [pK1, seqs, eT_seq, run_sT1, run_sT2 hN, run_sT3 hN, run_sT4 hN, run_sT5, run_sT6 hN,
    run_sT7, run_sT8 hN hX]
  ring

theorem eT_prog_main (hN : 1 ≤ N) (hK : 1 ≤ K) :
    exactTime prog (store0 n N K W j neg X) = exactTime setUn (store0 n N K W j neg X) + 1 +
      exactTime setQ (Function.update (store0 n N K W j neg X) 10 (rep n)) +
      exactTime setE (run setQ (Function.update (store0 n N K W j neg X) 10 (rep n))) + 1 +
      exactTime pK1 (stT n N K W j neg X) := by
  have h1 : exactTime prog (store0 n N K W j neg X) = exactTime setUn (store0 n N K W j neg X) +
      exactTime (.ifBlank 1 pN0 pMain) (run setUn (store0 n N K W j neg X)) := rfl
  rw [h1, run_setUn, eT_ifBlank, if_neg (by simpa [store0] using pw_ne_nil hN)]
  have h2 : exactTime pMain (Function.update (store0 n N K W j neg X) 10 (rep n)) =
      exactTime setQ (Function.update (store0 n N K W j neg X) 10 (rep n)) +
      (exactTime setE (run setQ (Function.update (store0 n N K W j neg X) 10 (rep n))) +
      exactTime (.ifBlank 2 pK0 pK1) (run (seq setQ setE)
        (Function.update (store0 n N K W j neg X) 10 (rep n)))) := rfl
  rw [h2, run_pre hN, eT_ifBlank, if_neg (by simpa [stT, store0] using pw_ne_nil hK)]
  ring

end Steps

end AutTM

end SigabaNeo.Circuit.RingOps
