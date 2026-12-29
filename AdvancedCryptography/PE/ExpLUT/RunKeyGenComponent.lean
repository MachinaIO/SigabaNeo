import PE.ExpLUT.RunKeyGenBuf

/-!
# The Components of `keyGen` on buffers of ring elements

For each Component of the computation of `keyGen`: the elements its calls read (`reads_*`, for any
parameters, so that no size is unfolded), and its meaning on inputs that are lists of ring
elements (`meaning_*`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib

/-! ### Reads -/

section Reads

variable (κ : ℕ) (s : Store) (env : String → ℕ)

theorem reads_GInvT (r0 : Ref) (n N K : ℕ) :
    (GInvT.inputs.zip [r0]).map (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (GInvT.env [n, N, K]))) =
      [rdRef κ s env r0 (2 * n * N)] := by
  simp only [GInvT, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_GDec (r0 : Ref) (n N K : ℕ) :
    (GDec.inputs.zip [r0]).map (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (GDec.env [n, N, K]))) =
      [rdRef κ s env r0 (n * N)] := by
  simp only [GDec, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_RAdd (r0 r1 : Ref) (n N K : ℕ) :
    (RAdd.inputs.zip [r0, r1]).map (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (RAdd.env [n, N, K]))) =
      [rdRef κ s env r0 (n * N), rdRef κ s env r1 (n * N)] := by
  simp only [RAdd, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_RSub (r0 r1 : Ref) (n N K : ℕ) :
    (RSub.inputs.zip [r0, r1]).map (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (RSub.env [n, N, K]))) =
      [rdRef κ s env r0 (n * N), rdRef κ s env r1 (n * N)] := by
  simp only [RSub, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_MatMulT (r0 r1 : Ref) (m n p N K : ℕ) :
    (MatMulT.inputs.zip [r0, r1]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (MatMulT.env [m, n, p, N, K]))) =
      [rdRef κ s env r0 (m * n * N), rdRef κ s env r1 (p * n * N)] := by
  simp only [MatMulT, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_VecMat (r0 r1 : Ref) (m n N K : ℕ) :
    (VecMat.inputs.zip [r0, r1]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (VecMat.env [m, n, N, K]))) =
      [rdRef κ s env r0 (m * N), rdRef κ s env r1 (m * n * N)] := by
  simp only [VecMat, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_Aut (r0 : Ref) (n N K W j neg : ℕ) :
    (Aut.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (Aut.env [n, N, K, W, j, neg]))) =
      [rdRef κ s env r0 (n * N)] := by
  simp only [Aut, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_ScaleG (r0 r1 : Ref) (m N K : ℕ) :
    (ScaleG.inputs.zip [r0, r1]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (ScaleG.env [m, N, K]))) =
      [rdRef κ s env r0 (m * N), rdRef κ s env r1 (2 * N)] := by
  simp only [ScaleG, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_LutCoefs (r0 r1 : Ref) (N K b E : ℕ) :
    (LutCoefs.inputs.zip [r0, r1]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (LutCoefs.env [N, K, b, E]))) =
      [rdRef κ s env r0 (2 ^ b), rdRef κ s env r1 1] := by
  simp only [LutCoefs, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_RotBlocks (r0 : Ref) (W m w c neg : ℕ) :
    (RotBlocks.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (RotBlocks.env [W, m, w, c, neg]))) =
      [rdRef κ s env r0 (W * m)] := by
  simp only [RotBlocks, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_InBox (r0 : Ref) (n N K B C : ℕ) :
    (InBox.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (InBox.env [n, N, K, B, C]))) =
      [rdRef κ s env r0 (n * N)] := by
  simp only [InBox, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_MonoMul (r0 : Ref) (N K E m : ℕ) :
    (MonoMul.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (MonoMul.env [N, K, E, m]))) =
      [rdRef κ s env r0 1] := by
  simp only [MonoMul, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]

theorem reads_Mask (r0 r1 : Ref) (n w : ℕ) :
    (Mask.inputs.zip [r0, r1]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (Mask.env [n, w]))) =
      [rdRef κ s env r0 1, rdRef κ s env r1 n] := by
  simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_Unpack (r0 : Ref) (n w : ℕ) :
    (Unpack.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (Unpack.env [n, w]))) =
      [rdRef κ s env r0 n] := by
  simp only [Unpack, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_Pack (r0 : Ref) (n w : ℕ) :
    (Pack.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (Pack.env [n, w]))) =
      [rdRef κ s env r0 (n * w)] := by
  simp only [Pack, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem reads_Frame (r0 : Ref) (n : ℕ) :
    (Frame.inputs.zip [r0]).map
        (fun q => rdRef κ s env q.2 (q.1.count.eval 0 (Frame.env [n]))) =
      [rdRef κ s env r0 n] := by
  simp only [Frame, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

end Reads

/-! ### Meanings on lists of ring elements -/

section Meanings

variable {N K : ℕ} (hK : 0 < K) (cs : List Bool)
include hK

theorem meaning_GInvT (n : ℕ) (f : ℕ → RR N K) :
    GInvT.meaning [n, N, K] [rlist N K (2 * n) f] cs =
      [rlist N K (n * (2 * K)) fun q => binaryDigit (f (q % (2 * K) / K * n + q / (2 * K))) (q % K)] := by
  rw [show GInvT.meaning [n, N, K] [rlist N K (2 * n) f] cs = [rlist N K (n * (2 * K)) fun q =>
    binaryDigit (relems N K (rlist N K (2 * n) f) (q % (2 * K) / K * n + q / (2 * K))) (q % K)] from rfl]
  congr 1
  refine rlist_congr fun q hq => ?_
  have h1 : q % (2 * K) / K ≤ 1 := by
    have := Nat.mod_lt q (show 0 < 2 * K by omega)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr (by omega))
  have h2 : q / (2 * K) < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq
  rw [relems_rlist_RunKeyGenBuf hK _ (by nlinarith)]

theorem meaning_GDec (n : ℕ) (f : ℕ → RR N K) :
    GDec.meaning [n, N, K] [rlist N K n f] cs =
      [rlist N K (n * K) fun q => binaryDigit (f (q / K)) (q % K)] := by
  rw [show GDec.meaning [n, N, K] [rlist N K n f] cs =
    [rlist N K (n * K) fun q => binaryDigit (relems N K (rlist N K n f) (q / K)) (q % K)] from rfl]
  congr 1
  refine rlist_congr fun q hq => ?_
  rw [relems_rlist_RunKeyGenBuf hK _ ((Nat.div_lt_iff_lt_mul hK).mpr hq)]

theorem meaning_RAdd (n : ℕ) (f g : ℕ → RR N K) :
    RAdd.meaning [n, N, K] [rlist N K n f, rlist N K n g] cs = [rlist N K n fun r => f r + g r] := by
  rw [show RAdd.meaning [n, N, K] [rlist N K n f, rlist N K n g] cs =
    [rlist N K n fun r => relems N K (rlist N K n f) r + relems N K (rlist N K n g) r] from rfl]
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist_RunKeyGenBuf hK _ hr, relems_rlist_RunKeyGenBuf hK _ hr]

theorem meaning_RSub (n : ℕ) (f g : ℕ → RR N K) :
    RSub.meaning [n, N, K] [rlist N K n f, rlist N K n g] cs = [rlist N K n fun r => f r - g r] := by
  rw [show RSub.meaning [n, N, K] [rlist N K n f, rlist N K n g] cs =
    [rlist N K n fun r => relems N K (rlist N K n f) r - relems N K (rlist N K n g) r] from rfl]
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist_RunKeyGenBuf hK _ hr, relems_rlist_RunKeyGenBuf hK _ hr]

theorem meaning_MatMulT (m n p : ℕ) (f g : ℕ → RR N K) :
    MatMulT.meaning [m, n, p, N, K] [rlist N K (m * n) f, rlist N K (p * n) g] cs =
      [rlist N K (m * p) fun r => ∑ c ∈ Finset.range n, f (r / p * n + c) * g (r % p * n + c)] := by
  rw [show MatMulT.meaning [m, n, p, N, K] [rlist N K (m * n) f, rlist N K (p * n) g] cs =
    [rlist N K (m * p) fun r => ∑ c ∈ Finset.range n, relems N K (rlist N K (m * n) f) (r / p * n + c) *
      relems N K (rlist N K (p * n) g) (r % p * n + c)] from rfl]
  congr 1
  refine rlist_congr fun r hr => Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hr
  have h1 : r / p < m := (Nat.div_lt_iff_lt_mul hp).mpr hr
  have h2 : r % p < p := Nat.mod_lt _ hp
  rw [relems_rlist_RunKeyGenBuf hK _ (by nlinarith), relems_rlist_RunKeyGenBuf hK _ (by nlinarith)]

theorem meaning_VecMat (m n : ℕ) (f g : ℕ → RR N K) :
    VecMat.meaning [m, n, N, K] [rlist N K m f, rlist N K (m * n) g] cs =
      [rlist N K n fun c => ∑ a ∈ Finset.range m, f a * g (a * n + c)] := by
  rw [show VecMat.meaning [m, n, N, K] [rlist N K m f, rlist N K (m * n) g] cs =
    [rlist N K n fun c => ∑ a ∈ Finset.range m, relems N K (rlist N K m f) a *
      relems N K (rlist N K (m * n) g) (a * n + c)] from rfl]
  congr 1
  refine rlist_congr fun c hc => Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [relems_rlist_RunKeyGenBuf hK _ ha', relems_rlist_RunKeyGenBuf hK _ (by nlinarith)]

theorem meaning_Aut (n W j neg : ℕ) (f : ℕ → RR N K) :
    Aut.meaning [n, N, K, W, j, neg] [rlist N K n f] cs =
      [rlist N K n fun r => sigmaE N K W (expOf W j neg) (f r)] := by
  rw [show Aut.meaning [n, N, K, W, j, neg] [rlist N K n f] cs =
    [rlist N K n fun r => sigmaE N K W (expOf W j neg) (relems N K (rlist N K n f) r)] from rfl]
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist_RunKeyGenBuf hK _ hr]

theorem meaning_ScaleG (m : ℕ) (f g : ℕ → RR N K) :
    ScaleG.meaning [m, N, K] [rlist N K m f, rlist N K 2 g] cs =
      [rlist N K (m * (2 * K)) fun q => f (q / (2 * K)) * g (q % (2 * K) / K) * gad N K (q % K)] := by
  rw [show ScaleG.meaning [m, N, K] [rlist N K m f, rlist N K 2 g] cs =
    [rlist N K (m * (2 * K)) fun q => relems N K (rlist N K m f) (q / (2 * K)) *
      relems N K (rlist N K 2 g) (q % (2 * K) / K) * gad N K (q % K)] from rfl]
  congr 1
  refine rlist_congr fun q hq => ?_
  have h1 : q % (2 * K) / K < 2 := by
    have := Nat.mod_lt q (show 0 < 2 * K by omega)
    exact (Nat.div_lt_iff_lt_mul hK).mpr (by omega)
  have h2 : q / (2 * K) < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq
  rw [relems_rlist_RunKeyGenBuf hK _ h2, relems_rlist_RunKeyGenBuf hK _ h1]

end Meanings

end AdvancedCryptography.ExpLUT.Arch
