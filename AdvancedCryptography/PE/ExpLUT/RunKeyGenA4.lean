import PE.ExpLUT.RunKeyGenA3

/-!
# Part A of `keyGen`: the values the calls write

For each call of `keyMidA`, the value its Component computes from buffers holding matrices
(`Y_*`), and the copies between buffers of ring elements.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-- A reference at element `0`. -/
def r0 (b : String) : Ref := { buf := b, idx := { base := 0, terms := [] } }

theorem r0_idx (κ : ℕ) (env : String → ℕ) (b : String) : (r0 b).idx.eval κ env = 0 := by
  simp [r0, Index.eval, Size.eval]

variable {D : Dims} {κ : ℕ} {env : String → ℕ} (he : EnvA D κ env) (s : Store)

theorem gv_bound {q : ℕ} (hq : q < 2 * D.K * (2 * D.K)) :
    q % (2 * D.K) / D.K * (2 * D.K) + q / (2 * D.K) < 4 * D.K := by
  have hK := D.K_pos
  have h1 : q % (2 * D.K) / D.K ≤ 1 := by
    have := Nat.mod_lt q (show 0 < 2 * D.K by omega)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr (by omega))
  have h2 : q / (2 * D.K) < 2 * D.K := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq
  interval_cases h : q % (2 * D.K) / D.K <;> omega

include he in
/-- **`GInvT⟨2K⟩`** of a matrix. -/
theorem Y_ginv {x : Ref} {n o : ℕ} {f : ℕ → Rg D} (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = o * D.N) (hn : o + 4 * D.K ≤ n)
    (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hf : ∀ q < 4 * D.K, f (o + q) = matF D A q)
    (cs : List Bool) :
    GInvT.meaning ((["C2", "N", "K"] : List Size).map (·.eval κ env))
      ((GInvT.inputs.zip [x]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (GInvT.env ((["C2", "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (2 * D.K * (2 * D.K)) (gvF A)] := by
  have hps : (["C2", "N", "K"] : List Size).map (·.eval κ env) = [2 * D.K, D.N, D.K] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.C2, he.N, he.K]
  rw [hps, reads_GInvT, rdRef_hasR (m := 2 * (2 * D.K)) hx hi (by omega), meaning_GInvT D.K_pos]
  congr 1
  refine rlist_congr fun q hq => ?_
  unfold gvF
  rw [hf _ (gv_bound hq)]

include he in
/-- **`MatMulT⟨4K, 4K², 1⟩`**: `mulPK`. -/
theorem Y_mulPK {x y : Ref} {n o n' : ℕ} {f g : ℕ → Rg D} (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = o * D.N) (hn : o + 16 * D.K ^ 3 ≤ n)
    (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (hf : ∀ q < 16 * D.K ^ 3, f (o + q) = adF Ad q)
    (hy : HasR D.N D.K s y.buf n' g) (hyi : y.idx.eval κ env = 0) (hn' : 4 * D.K * D.K ≤ n')
    (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hg : ∀ q < 4 * D.K * D.K, g q = gvF A q)
    (cs : List Bool) :
    MatMulT.meaning ((["M4", "G4", 1, "N", "K"] : List Size).map (·.eval κ env))
      ((MatMulT.inputs.zip [x, y]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MatMulT.env ((["M4", "G4", 1, "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (4 * D.K) (matF D (mulPK (setting D) A Ad))] := by
  have hps : (["M4", "G4", 1, "N", "K"] : List Size).map (·.eval κ env) =
      [4 * D.K, 4 * D.K * D.K, 1, D.N, D.K] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.M4, he.G4, he.N, he.K]
  have h16 : 4 * D.K * (4 * D.K * D.K) = 16 * D.K ^ 3 := by ring
  rw [hps, reads_MatMulT, rdRef_hasR (m := 4 * D.K * (4 * D.K * D.K)) hx hi (by omega),
    rdRef_hasR (o := 0) (m := 1 * (4 * D.K * D.K)) hy (by rw [hyi]; simp) (by omega),
    meaning_MatMulT D.K_pos, Nat.mul_one]
  congr 1
  refine rlist_congr fun r hr => ?_
  obtain ⟨a, j, rfl⟩ := exists_entry hr
  rw [matF_idx, ← mulPK_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
  have hr' : (a : ℕ) * (2 * D.K) + colIdx j < 4 * D.K := hr
  rw [hf _ (by nlinarith), hg _ hc']

include he in
/-- **`MatMulT⟨2, 2K, 2K⟩`**: `H G⁻¹(M)`. -/
theorem Y_mulG {x y : Ref} {n o n' : ℕ} {f g : ℕ → Rg D} (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = o * D.N) (hn : o + 4 * D.K ≤ n)
    (Hm : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hf : ∀ q < 4 * D.K, f (o + q) = matF D Hm q)
    (hy : HasR D.N D.K s y.buf n' g) (hyi : y.idx.eval κ env = 0) (hn' : 4 * D.K * D.K ≤ n')
    (M : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hg : ∀ q < 4 * D.K * D.K, g q = gvF M q)
    (cs : List Bool) :
    MatMulT.meaning (([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env))
      ((MatMulT.inputs.zip [x, y]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MatMulT.env (([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (4 * D.K) (matF D (Hm * (setting D).ginv M))] := by
  have hps : ([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env) =
      [2, 2 * D.K, 2 * D.K, D.N, D.K] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.C2, he.N, he.K]
  rw [hps, reads_MatMulT, rdRef_hasR (m := 2 * (2 * D.K)) hx hi (by omega),
    rdRef_hasR (o := 0) (m := 2 * D.K * (2 * D.K)) hy (by rw [hyi]; simp) (by nlinarith),
    meaning_MatMulT D.K_pos, show 2 * (2 * D.K) = 4 * D.K by ring]
  congr 1
  refine rlist_congr fun r hr => ?_
  obtain ⟨a, j, rfl⟩ := exists_entry hr
  rw [matF_idx, ← mulG_sum Hm M (fun q => f (o + q)) hf a j]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  rw [Nat.zero_add, hg _ (by
    have := Nat.mod_lt ((a : ℕ) * (2 * D.K) + colIdx j) (show 0 < 2 * D.K by have := D.K_pos; omega)
    nlinarith)]

include he in
/-- **`Aut⟨4K, …, 2^t, 0⟩`**: `σ_{g_t}` of a matrix. -/
theorem Y_aut {x : Ref} {n o t : ℕ} {f : ℕ → Rg D} (ht : env "t" = t) (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = o * D.N) (hn : o + 4 * D.K ≤ n)
    (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hf : ∀ q < 4 * D.K, f (o + q) = matF D A q)
    (cs : List Bool) :
    Aut.meaning ((["M4", "N", "K", "W", .pow2 "t", 0] : List Size).map (·.eval κ env))
      ((Aut.inputs.zip [x]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (Aut.env ((["M4", "N", "K", "W", .pow2 "t", 0] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (4 * D.K) (matF D (autMat (setting D) ((setting D).kf t) A))] := by
  have hps : (["M4", "N", "K", "W", .pow2 "t", 0] : List Size).map (·.eval κ env) =
      [4 * D.K, D.N, D.K, 2 ^ D.b, 2 ^ t, 0] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.M4, he.N, he.K, he.W, ht]
  rw [hps, reads_Aut, rdRef_hasR (m := 4 * D.K) hx hi hn, meaning_Aut D.K_pos]
  congr 1
  refine rlist_congr fun r hr => ?_
  obtain ⟨a, j, rfl⟩ := exists_entry hr
  rw [matF_idx, hf _ hr, matF_idx, sigmaE_kf]
  rfl

include he in
/-- **`ScaleG⟨1⟩`**: a row of `α G`. -/
theorem Y_scaleG {x y : Ref} {n o n' : ℕ} {f fe : ℕ → Rg D} (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = o * D.N) (hn : o + 1 ≤ n)
    (hy : HasR D.N D.K s y.buf n' fe) (hyi : y.idx.eval κ env = 0) (hn' : 2 ≤ n')
    (e : ℕ → Rg D) (hfe : ∀ r < 2, fe r = e r) (cs : List Bool) :
    ScaleG.meaning (([1, "N", "K"] : List Size).map (·.eval κ env))
      ((ScaleG.inputs.zip [x, y]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (ScaleG.env (([1, "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (2 * D.K) (sgF (f o) e)] := by
  have hps : ([1, "N", "K"] : List Size).map (·.eval κ env) = [1, D.N, D.K] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.N, he.K]
  rw [hps, reads_ScaleG, rdRef_hasR (m := 1) hx hi hn,
    rdRef_hasR (o := 0) (m := 2) hy (by rw [hyi]; simp) (by omega), meaning_ScaleG D.K_pos,
    Nat.one_mul]
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  have hK := D.K_pos
  have h1 : q / (2 * D.K) = 0 := Nat.div_eq_of_lt hq
  have h2 : q % (2 * D.K) / D.K < 2 := by
    have := Nat.mod_lt q (show 0 < 2 * D.K by omega)
    exact (Nat.div_lt_iff_lt_mul hK).mpr (by omega)
  unfold sgF
  rw [h1, Nat.add_zero, Nat.zero_add, hfe _ h2]

include he in
/-- **`RAdd⟨4K⟩`** of two matrices. -/
theorem Y_radd {x y : Ref} {n n' : ℕ} {f g : ℕ → Rg D} (hx : HasR D.N D.K s x.buf n f)
    (hi : x.idx.eval κ env = 0) (hn : 4 * D.K ≤ n)
    (hy : HasR D.N D.K s y.buf n' g) (hyi : y.idx.eval κ env = 0) (hn' : 4 * D.K ≤ n')
    (A B : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (hf : ∀ q < 4 * D.K, f q = matF D A q)
    (hg : ∀ q < 4 * D.K, g q = matF D B q) (cs : List Bool) :
    RAdd.meaning ((["M4", "N", "K"] : List Size).map (·.eval κ env))
      ((RAdd.inputs.zip [x, y]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (RAdd.env ((["M4", "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (4 * D.K) (matF D (A + B))] := by
  have hps : (["M4", "N", "K"] : List Size).map (·.eval κ env) = [4 * D.K, D.N, D.K] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.M4, he.N, he.K]
  rw [hps, reads_RAdd, rdRef_hasR (o := 0) (m := 4 * D.K) hx (by rw [hi]; simp) (by omega),
    rdRef_hasR (o := 0) (m := 4 * D.K) hy (by rw [hyi]; simp) (by omega), meaning_RAdd D.K_pos]
  congr 1
  refine rlist_congr fun r hr => ?_
  obtain ⟨a, j, rfl⟩ := exists_entry hr
  simp only [Nat.zero_add]
  rw [hf _ hr, hg _ hr, matF_idx, matF_idx, matF_idx]
  exact (Matrix.add_apply A B a j).symm

include he in
/-- **`MonoMul⟨N, K, 1, 0⟩`**: the ring element `1`. -/
theorem Y_mono {x : Ref} (hx : rdRef κ s env x 1 = [0]) (cs : List Bool) :
    MonoMul.meaning ((["N", "K", 1, 0] : List Size).map (·.eval κ env))
      ((MonoMul.inputs.zip [x]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MonoMul.env ((["N", "K", 1, 0] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K 1 (fun _ => 1)] := by
  have hps : (["N", "K", 1, 0] : List Size).map (·.eval κ env) = [D.N, D.K, 1, 0] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.N, he.K]
  rw [hps, reads_MonoMul, hx]
  have h1 : (monoX D.N : RR D.N D.K) ^ (0 * 0) = 1 := by rw [Nat.zero_mul, pow_zero]
  have h2 : rcoefs D.N D.K (1 : RR D.N D.K) = rlist D.N D.K 1 (fun _ => 1) := by simp [rlist]
  exact congrArg (fun v => [v]) ((congrArg (rcoefs D.N D.K) h1).trans h2)

end AdvancedCryptography.ExpLUT.Arch.KGA
