import SigabaNeoStd.Examples.Regev.ReductionCostBoundDesc
import SigabaNeoStd.Examples.Regev.ReductionCostBoundSetup

/-!
# The cost of the reduction: description length of its graph

The description length of `rgraph C A kA a` is at most `Kd · (M + 1) ^ 3` when `M` bounds the
constants of the reduction and the description length of `A` (`Red.descLen_rgraph`), where `Kd`
depends only on the machines of the reduction's operations.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph SigabaNeo.Program

theorem size_mul_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : Nat.size (a * b) ≤ 2 * M := by
  apply Nat.size_le.mpr
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  calc a * b ≤ M * M := Nat.mul_le_mul ha hb
    _ < 2 ^ M * 2 ^ M := Nat.mul_lt_mul'' h1 h1
    _ = 2 ^ (2 * M) := by ring

section Own

variable (C : Consts) (M : ℕ)

theorem buffersLen_own (hM : Bnd C M) : buffersLen (ownBuffers C C.κ) ≤ 400 * (M + 1) := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have := size_mul_le hQ hL; have := size_mul_le hQ hV
  have := size_le_self C.κ; have := size_le_self C.L; have := size_le_self C.Q
  have := size_le_self C.W; have := size_le_self C.V; have := size_le_self C.m
  have := size_le_self C.n; have := size_le_self C.K; have := size_le_self (C.m * C.n)
  have := size_le_self C.PK; have := size_le_self C.Lans; have := size_le_self C.Nx
  have := size_le_self C.Z
  simp only [buffersLen, ownBuffers, scratch, cbuf, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sizeLen_const, Nat.size_one,
    s_r_x, s_r_xl, s_r_A, s_r_b, s_r_pk, s_r_bit, s_r_used, s_r_keys, s_r_lens, s_r_vals,
    s_r_cnt, s_r_Vn, s_r_PKn, s_r_CTn, s_r_zero, s_r_in, s_r_inl, s_r_il, s_r_Z, s_r_q, s_r_k,
    s_r_a, s_r_al, s_r_l, s_r_j, s_r_lt, s_r_eq, s_r_t, s_r_hit, s_r_fd, s_r_y, s_r_wr, s_r_ok,
    s_r_mu, s_r_r, s_r_U, s_r_v]
  generalize C.V = cV at *; generalize C.m = cm at *; generalize C.n = cn at *
  generalize C.K = cK at *; generalize C.PK = cPK at *; generalize C.CT = cCT at *
  generalize C.Lans = cLans at *; generalize C.Nx = cNx at *; generalize C.Z = cZ at *
  linarith

end Own

section SetupLen

variable (C : Consts) (A : Implementation) (M : ℕ) (j : String)

theorem len_fill (hM : Bnd C M) (ins : List String) (shapes : List (ℕ × ℕ))
    (hb : ∀ b ∈ ins, b.length ≤ M) (hlw : ∀ x, sizeLen (lexp A x) + sizeLen (wexp A x) ≤ M) :
    ∀ n ∈ fillInputs C A ins shapes C.κ, nodeLen n ≤ Kq M := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have := size_le_self C.κ; have := size_le_self C.W
  intro n hn
  unfold fillInputs at hn
  split at hn
  · simp at hn
  · rename_i b n0 w0 rest h
    have hbl : b.length ≤ M := hb b (List.of_mem_zip (h ▸ List.mem_cons_self)).1
    have := size_le_self (min C.κ (n0 * w0))
    have : min C.κ (n0 * w0) ≤ C.κ := min_le_left _ _
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hn
    rcases hn with (rfl | rfl) | ⟨⟨b', s'⟩, hm', rfl⟩
    · simp [nodeLen, sizeLen, refLen, indexLen, fr, Kq, Smax]; omega
    · have := hlw b
      simp [nodeLen, sizeLen, refLen, indexLen, fr, Kq, Smax, String.length_append, ap]; omega
    · have := hlw b'
      have : b'.length ≤ M := hb b' (List.of_mem_zip (h ▸ List.mem_cons_of_mem _ hm')).1
      simp [nodeLen, sizeLen, refLen, indexLen, fr, Kq, Smax, String.length_append, ap]; omega

theorem len_setup (hM : Bnd C M) (ins : List String) (shapes : List (ℕ × ℕ))
    (hb : ∀ b ∈ ins, b.length ≤ M) (hlw : ∀ x, sizeLen (lexp A x) + sizeLen (wexp A x) ≤ M) :
    nodeLen (setup C A j ins shapes) ≤ Kh M j + (ins.length + 1) * Kq M := by
  have hf := sum_le_len_mul nodeLen (Kq M) _ (len_fill C A M hM ins shapes hb hlw)
  have hl := fillInputs_length C A ins shapes C.κ
  have hl' := Nat.mul_le_mul_right (Kq M) hl
  rw [setup, nodeLen_seq, List.map_append, List.sum_append]
  generalize fillInputs C A ins shapes C.κ = fl at hf hl hl' ⊢
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have := size_le_self C.κ; have := size_le_self C.W; have := size_le_self C.V
  have := size_le_self C.m; have := size_le_self C.n; have := size_le_self C.K
  have := size_le_self C.PK; have := size_le_self C.CT; have := size_le_self C.Nx
  have := size_le_self (C.m * C.n)
  have hb' : Nat.size C.bit.toNat ≤ 1 := by cases C.bit <;> simp [Nat.size]
  simp [nodeLen, sizeLen, refLen, indexLen, fr, frj, frc, Kh, Smax]
  generalize C.V = cV at *; generalize C.m = cm at *; generalize C.n = cn at *
  generalize C.K = cK at *; generalize C.PK = cPK at *; generalize C.CT = cCT at *
  generalize C.Nx = cNx at *
  linarith

end SetupLen

section SubLen

variable (C : Consts) (A : Implementation) (M D : ℕ)

/-- The description of a subgraph (a summand of `subgraphsLen`). -/
def sgT (g : Subgraph) : ℕ :=
  1 + g.name.length + nodeLen g.body + ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum

theorem sgT_le {g : Subgraph} (hg : g ∈ A.subgraphs) : sgT g ≤ descLen A := by
  rw [descLen_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := sgT) hg)
  have : subgraphsLen A.subgraphs = (A.subgraphs.map sgT).sum := rfl
  omega

theorem len_wb (x : String) (hx : x.length ≤ descLen A) :
    1 + (wb A x).length ≤ 2 * descLen A + 3 := by
  have := pre_length A
  have : "b".length = 1 := rfl
  simp only [wb, String.length_append]
  omega

theorem len_wl (x : String) (hx : x.length ≤ descLen A) :
    1 + (wl A x).length ≤ 2 * descLen A + 3 := by
  have := pre_length A
  have : "l".length = 1 := rfl
  simp only [wl, String.length_append]
  omega

theorem len_subgraph (hM : Bnd C M) (hD : descLen A ≤ D) {g : Subgraph} (hg : g ∈ A.subgraphs) :
    sgT (subgraph A (handle C (jv A)) g) ≤
      (Fx M (jv A) D (2 * D + 3) + 2 + 2 * D * (2 * D + 3)) * sgT g := by
  have hbody : nodeLen g.body ≤ descLen A := le_trans (by simp only [sgT]; omega) (sgT_le A hg)
  have hxf := len_xf C A M D (2 * D + 3) (fun x => .var (wl A x)) hM
    (fun x hx => by
      have := len_wl A x (names_length A (GN_names A hx))
      simp only [sizeLen]; omega) hD
    (fun x => .var (if x ∈ g.bufParams then wb A x else wl A x)) g.body
    (fun x hx => by
      have hx' := le_trans (names_len g.body x hx) hbody
      split
      · have := len_wb A x hx'; simp only [sizeLen]; omega
      · have := len_wl A x hx'; simp only [sizeLen]; omega)
  have hb1 : ((g.bufParams.map (wb A)).map (1 + ·.length)).sum ≤ D * (2 * D + 3) := by
    rw [List.map_map]
    refine le_trans (sum_le_len_mul _ (2 * D + 3) _ fun x hx => ?_) ?_
    · have := len_wb A x (le_trans (strs_len (g.sizeParams ++ g.bufParams) x
        (by simp [hx])) (le_trans (by simp only [sgT]; omega) (sgT_le A hg)))
      show 1 + _ ≤ _; omega
    · exact Nat.mul_le_mul_right _ (le_trans (bufParams_length A hg) hD)
  have hb2 : (((GN A).map (wl A)).map (1 + ·.length)).sum ≤ D * (2 * D + 3) := by
    rw [List.map_map]
    refine le_trans (sum_le_len_mul _ (2 * D + 3) _ fun x hx => ?_) ?_
    · have := len_wl A x (names_length A (GN_names A hx))
      show 1 + _ ≤ _; omega
    · exact Nat.mul_le_mul_right _ (le_trans (GN_length A) hD)
  have hb3 : ((g.bufParams.map (ap ++ ·)).map (1 + ·.length)).sum ≤
      2 * (g.bufParams.map (1 + ·.length)).sum := by
    rw [List.map_map]
    exact sum_map_le_mul 2 _ _ _ fun x _ => by simp [ap]; omega
  have hF := two_le_Fx M D (2 * D + 3) (jv A)
  simp only [sgT, subgraph, List.map_append, List.sum_append] at hxf hb1 hb2 hb3 ⊢
  generalize Fx M (jv A) D (2 * D + 3) = F at *
  generalize ((g.bufParams.map (wb A)).map (1 + ·.length)).sum = s1 at *
  generalize (((GN A).map (wl A)).map (1 + ·.length)).sum = s2 at *
  generalize ((g.bufParams.map (ap ++ ·)).map (1 + ·.length)).sum = s3 at *
  generalize (g.bufParams.map (1 + ·.length)).sum = s4 at *
  generalize (g.sizeParams.map (1 + ·.length)).sum = s5 at *
  generalize nodeLen g.body = nb at *
  generalize nodeLen (Node.xf A (handle C (jv A)) _ _ g.body) = nx at *
  rw [show 2 * D * (2 * D + 3) = 2 * (D * (2 * D + 3)) by ring]
  generalize D * (2 * D + 3) = E at *
  have h3 : (2 * E) * 1 ≤ (2 * E) * (1 + g.name.length + nb + (s5 + s4)) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem subgraphsLen_rgraph (hM : Bnd C M) (hD : descLen A ≤ D) :
    subgraphsLen (A.subgraphs.map (subgraph A (handle C (jv A)))) ≤
      (Fx M (jv A) D (2 * D + 3) + 2 + 2 * D * (2 * D + 3)) * descLen A := by
  have : subgraphsLen (A.subgraphs.map (subgraph A (handle C (jv A)))) =
      ((A.subgraphs.map (subgraph A (handle C (jv A)))).map sgT).sum := rfl
  rw [this, List.map_map]
  refine le_trans (sum_map_le_mul _ _ sgT _ fun g hg => len_subgraph C A M D hM hD hg) ?_
  refine Nat.mul_le_mul_left _ ?_
  rw [descLen_eq]
  have : subgraphsLen A.subgraphs = (A.subgraphs.map sgT).sum := rfl
  omega

end SubLen

section Main

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (M : ℕ)

/-- The description of an algorithm (a summand of `algorithmsLen`). -/
def alT (a : Algorithm) : ℕ :=
  1 + a.name.length + nodeLen a.body + ((a.inputs ++ a.outputs).map (1 + ·.length)).sum

theorem alT_le (ha : a ∈ A.algorithms) : alT a ≤ descLen A := by
  rw [descLen_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := alT) ha)
  have : algorithmsLen A.algorithms = (A.algorithms.map alT).sum := rfl
  omega

theorem len_main (hM : Bnd C M) (hD2 : 2 * descLen A + 2 ≤ M) (ha : a ∈ A.algorithms) :
    alT (mainAlg C A kA a) ≤ 15 + Kh M (jv A) + (descLen A + 1) * Kq M +
      Fx M (jv A) (descLen A) (descLen A + 1) * descLen A + 2 * descLen A := by
  have hT := alT_le A a ha
  have hin : ∀ b ∈ a.inputs, b.length ≤ M := fun b hb => by
    have := strs_len (a.inputs ++ a.outputs) b (by simp [hb])
    simp only [alT] at hT; omega
  have hinl : a.inputs.length ≤ descLen A := by
    have := strs_count (a.inputs ++ a.outputs)
    simp only [alT, List.length_append] at hT this; omega
  have hs := len_setup C A M (jv A) hM a.inputs (Program.shapes A kA a.inputs) hin
    (fun x => by have := sizeLen_lexp A x; have := sizeLen_wexp A x; omega)
  have ht := len_xf C A M (descLen A) (descLen A + 1) (wexp A) hM
    (fun x _ => sizeLen_wexp A x) le_rfl (wexp A) a.body (fun x _ => sizeLen_wexp A x)
  have hout : ((a.outputs.map (ap ++ ·)).map (1 + ·.length)).sum ≤
      2 * (a.outputs.map (1 + ·.length)).sum := by
    rw [List.map_map]
    exact sum_map_le_mul 2 _ _ _ fun x _ => by simp [ap]; omega
  have hq := Nat.mul_le_mul_right (Kq M) (Nat.add_le_add_right hinl 1)
  have hb := Nat.mul_le_mul_left (Fx M (jv A) (descLen A) (descLen A + 1))
    (show nodeLen a.body ≤ descLen A by simp only [alT] at hT; omega)
  simp only [alT, mainAlg, List.map_append, List.sum_append, nodeLen, nodeLenAll] at hT hout ⊢
  change nodeLen (top A (handle C (jv A)) a.body) ≤ _ at ht
  have : ((["r.x", "r.xl"]).map (1 + ·.length)).sum = 9 := rfl
  have : "main".length = 4 := rfl
  omega

theorem buffersLen_append (l1 l2 : List Buffer) :
    buffersLen (l1 ++ l2) = buffersLen l1 + buffersLen l2 := by
  simp [buffersLen, List.map_append, List.sum_append]

theorem descLen_rgraph_le (hM : Bnd C M) (hD2 : 2 * descLen A + 2 ≤ M) (ha : a ∈ A.algorithms) :
    descLen (rgraph C A kA a) ≤ 3 * descLen A + 400 * (M + 1) +
      (Fx M (jv A) (descLen A) (2 * descLen A + 3) + 2 + 2 * descLen A * (2 * descLen A + 3)) *
        descLen A +
      (15 + Kh M (jv A) + (descLen A + 1) * Kq M +
      Fx M (jv A) (descLen A) (descLen A + 1) * descLen A + 2 * descLen A) := by
  have h1 := buffersLen_own C M hM
  have h2 := buffersLen_prefixed_le ap A.buffers
  have h3 := subgraphsLen_rgraph C A M (descLen A) hM le_rfl
  have h4 := len_main C A kA a M hM hD2 ha
  have h5 : sizesLen A.sizes + buffersLen A.buffers ≤ descLen A := by rw [descLen_eq A]; omega
  rw [descLen_eq]
  have : algorithmsLen [mainAlg C A kA a] = alT (mainAlg C A kA a) := by
    simp [algorithmsLen, alT]
  simp only [rgraph, buffersLen_append]
  rw [this]
  rw [show 1 + ap.length = 2 from rfl] at h2
  omega

end Main

section Poly

theorem jv_length (A : Implementation) : (jv A).length ≤ descLen A + 2 := by
  have := pre_length A
  have : "j".length = 1 := rfl
  simp only [jv, String.length_append]; omega

theorem Kh_le (M : ℕ) (j : String) (hj : j.length ≤ M + 1) :
    Kh M j ≤ (20 * Smax + 2600) * (M + 1) := by
  simp only [Kh]; nlinarith

theorem Kq_le (M : ℕ) : Kq M ≤ (Smax + 200) * (M + 1) := by
  simp only [Kq]; nlinarith

theorem Fx_le (M D H : ℕ) (j : String) (hj : j.length ≤ M + 1) (hD : D ≤ M + 1)
    (hH : H ≤ 5 * (M + 1)) : Fx M j D H ≤ (121 * Smax + 16000) * (M + 1) ^ 2 := by
  have h1 := Kh_le M j hj
  have h2 := Kq_le M
  have h3 : D * H ≤ (M + 1) * (5 * (M + 1)) := Nat.mul_le_mul hD hH
  have h4 : Smax * (M + 1) ≤ Smax * (M + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have h5 : (M + 1) ≤ (M + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  simp only [Fx]
  nlinarith

theorem descLen_rgraph (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (M : ℕ)
    (hM : Bnd C M) (hD2 : 2 * descLen A + 2 ≤ M) (ha : a ∈ A.algorithms) :
    descLen (rgraph C A kA a) ≤ 300 * (Smax + 200) * (M + 1) ^ 3 := by
  have h0 := descLen_rgraph_le C A kA a M hM hD2 ha
  have hj : (jv A).length ≤ M + 1 := by have := jv_length A; omega
  have hD : descLen A ≤ M + 1 := by omega
  have hD1 : descLen A + 1 ≤ M + 1 := by omega
  have f1 := Fx_le M (descLen A) (2 * descLen A + 3) (jv A) hj hD (by omega)
  have f2 := Fx_le M (descLen A) (descLen A + 1) (jv A) hj hD (by omega)
  have k1 := Kh_le M (jv A) hj
  have k2 := Kq_le M
  have hX : 1 ≤ M + 1 := by omega
  clear hD2 hM
  generalize Fx M (jv A) (descLen A) (2 * descLen A + 3) = F1 at *
  generalize Fx M (jv A) (descLen A) (descLen A + 1) = F2 at *
  generalize Kh M (jv A) = Kh' at *
  generalize Kq M = Kq' at *
  generalize descLen (rgraph C A kA a) = R at *
  generalize descLen A = D at *
  generalize Smax = S at *
  generalize M + 1 = X at *
  have hX2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX3 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX (by norm_num)
  have e1 : F1 * D ≤ (121 * S + 16000) * X ^ 2 * X := Nat.mul_le_mul f1 hD
  have e2 : F2 * D ≤ (121 * S + 16000) * X ^ 2 * X := Nat.mul_le_mul f2 hD
  have e3 : 2 * D * (2 * D + 3) * D ≤ 2 * X * (5 * X) * X :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) (by omega)) hD
  have e4 : (D + 1) * Kq' ≤ X * ((S + 200) * X) := Nat.mul_le_mul hD1 k2
  have e5 : S * X ≤ S * X ^ 3 := Nat.mul_le_mul_left _ (le_trans hX2 hX3)
  have e6 : S * X ^ 2 ≤ S * X ^ 3 := Nat.mul_le_mul_left _ hX3
  have e7 : S ≤ S * X ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  have p2 : X ^ 2 * X = X ^ 3 := by ring
  have p1 : X * X = X ^ 2 := by ring
  rw [Nat.add_mul, Nat.add_mul] at h0
  nlinarith

end Poly

end SigabaNeo.Examples.Regev.Red
