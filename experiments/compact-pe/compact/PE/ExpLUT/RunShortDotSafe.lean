import PE.ExpLUT.RunStepEnv

/-!
# Safety of the short tensor rows

`safe_tensorRowsS_of`: the short tensor rows `ShortDot.tensorRowsS` are safe wherever the
`VecMat` tensor rows `tensorRows` are, when `Ak` has `3N + 1` words (`scratch_envG`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.ShortDot
open SigabaNeo SigabaNeo.Circuit

/-! ### Safety -/

section Safety
variable {impl : Implementation} {κ : ℕ}

theorem eval_bind_buf {v : String} (hv : NoBufVar impl v) {nm : String} {b : Buffer}
    (hb : impl.buffer? nm = some b) (e : String → ℕ) (k : ℕ) :
    b.length.eval κ (bindVar e v k) = b.length.eval κ e ∧
      b.width.eval κ (bindVar e v k) = b.width.eval κ e := by
  have key : ∀ (s : Size), v ∉ s.vars → s.eval κ (bindVar e v k) = s.eval κ e := fun s hs =>
    eval_congr κ s _ _ fun z hz => by
      have : z ≠ v := fun h => hs (h ▸ hz)
      simp [bindVar, this]
  have h := hv b (mem_of_buffer? impl hb)
  exact ⟨key _ h.1, key _ h.2⟩

theorem outShape_short (o : Short.Op) (K : ℕ) : OutShape (Short.component o) [K] :=
  outShape_one _ _ _ rfl (fun xs _ => [Short.value o (par [K] 0) ((port xs 0).getD 0 0)
      ((port xs 1).getD 0 0)]) (fun _ _ => rfl)
    (fun _ _ => by simp [Short.component, Component.env, pt, Size.eval, par])
    (fun _ _ y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      simpa [Short.component, Component.env, pt, Size.eval, par] using Short.value_lt o K _ _)

/-- A word operation reading and writing single `K`-bit words in bounds is safe. -/
theorem safe_word (o : Short.Op) (imp : Impl (Short.component o)) {env : String → ℕ} {r0 r1 ro : Ref}
    (h0 : BufOK (fun b => r0.idx.eval κ env + 1 ≤ b.length.eval κ env ∧
      b.width.eval κ env ≤ env "K") (impl.buffer? r0.buf))
    (h1 : BufOK (fun b => r1.idx.eval κ env + 1 ≤ b.length.eval κ env ∧
      b.width.eval κ env ≤ env "K") (impl.buffer? r1.buf))
    (ho : BufOK (fun b => ro.idx.eval κ env + 1 ≤ b.length.eval κ env ∧
      env "K" ≤ b.width.eval κ env) (impl.buffer? ro.buf)) :
    Safe impl κ (.call ⟨Short.component o, imp⟩ ["K"] [r0, r1] [ro]) env := by
  refine ⟨rfl, rfl, ?_, fun _ => rfl, outShape_short o _, ?_⟩
  · intro q hq
    simp only [Short.component, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simpa [InOK, Short.component, Component.env, pt, Size.eval] using h0
    · simpa [InOK, Short.component, Component.env, pt, Size.eval] using h1
  · intro q hq
    simp only [Short.component, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    subst hq
    simpa [OutOK, Short.component, Component.env, pt, Size.eval] using ho

theorem vecMat_ins {x y z : Ref} {e : String → ℕ}
    (hv : Safe impl κ (.call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"] [x, y] [z]) e) :
    BufOK (fun b => x.idx.eval κ e + e "N" ≤ b.length.eval κ e ∧ b.width.eval κ e ≤ e "K")
      (impl.buffer? x.buf) ∧
    BufOK (fun b => y.idx.eval κ e + e "N" ≤ b.length.eval κ e ∧ b.width.eval κ e ≤ e "K")
      (impl.buffer? y.buf) := by
  obtain ⟨-, -, hin, -⟩ := hv
  have h1 := hin (pt "x" (.mul "m" "N") "K", x) (by simp [VecMat])
  have h2 := hin (pt "M" (.mul (.mul "m" "n") "N") "K", y) (by simp [VecMat])
  simp (config := {decide := true}) [InOK, VecMat, Component.env, pt, Size.eval, lookup_cons_ite] at h1 h2
  exact ⟨h1, h2⟩

theorem eval_plusV' (κ : ℕ) (env : String → ℕ) (r : Ref) (v : String) :
    (plusV r v).idx.eval κ env = r.idx.eval κ env + env v := by
  simp [plusV, Index.eval, List.map_append, List.sum_append, Size.eval, Nat.add_assoc]

/-- A reference read at a ring start, shifted by a loop counter below `N`. -/
theorem shift_read {r : Ref} {e : String → ℕ} {v w : String} {a b : ℕ}
    (nv : NoBufVar impl v) (nw : NoBufVar impl w)
    (h : BufOK (fun B => r.idx.eval κ e + e "N" ≤ B.length.eval κ e ∧ B.width.eval κ e ≤ e "K")
      (impl.buffer? r.buf))
    {u : String} (hu : u = v ∨ u = w)
    (hr : r.idx.eval κ (bindVar (bindVar e v a) w b) = r.idx.eval κ e)
    (hN : bindVar (bindVar e v a) w b "N" = e "N") (hK : bindVar (bindVar e v a) w b "K" = e "K")
    (hlt : bindVar (bindVar e v a) w b u < e "N") :
    BufOK (fun B => (plusV r u).idx.eval κ (bindVar (bindVar e v a) w b) + 1 ≤
      B.length.eval κ (bindVar (bindVar e v a) w b) ∧
      B.width.eval κ (bindVar (bindVar e v a) w b) ≤ bindVar (bindVar e v a) w b "K")
      (impl.buffer? (plusV r u).buf) := by
  obtain ⟨B, hB, h1, h2⟩ := (bufOK_iff _ _).mp h
  refine (bufOK_iff _ _).mpr ⟨B, hB, ?_⟩
  have l1 := eval_bind_buf (κ := κ) nw hB (bindVar e v a) b
  have l2 := eval_bind_buf (κ := κ) nv hB e a
  rw [eval_plusV', hr, l1.1, l2.1, l1.2, l2.2, hK]
  exact ⟨by omega, h2⟩

theorem scratch_ok {e : String → ℕ} {p : ℕ}
    (hAk : impl.buffer? "Ak" = some ⟨"Ak", .mul "M4" "N", "K"⟩)
    (hp : p + 1 ≤ e "M4" * e "N") {r : Ref} (hrb : r.buf = "Ak") (hr : r.idx.eval κ e = p) :
    BufOK (fun b => r.idx.eval κ e + 1 ≤ b.length.eval κ e ∧ b.width.eval κ e ≤ e "K")
      (impl.buffer? r.buf) ∧
    BufOK (fun b => r.idx.eval κ e + 1 ≤ b.length.eval κ e ∧ e "K" ≤ b.width.eval κ e)
      (impl.buffer? r.buf) := by
  rw [hrb, hAk, hr]
  simp [Size.eval]; omega

/-- **Safety of the short dot row** from the safety of the `VecMat` dot row, when `Ak` holds
`3N + 1` words and the operands do not depend on the inner counters. -/
theorem safe_dotRowS_of {cols : Size} {x y : Ref} {z : String} {env : String → ℕ}
    (h : Safe impl κ (dotRow cols x y z) env)
    (nzi : NoBufVar impl "zi") (nci : NoBufVar impl "ci") (ncj : NoBufVar impl "cj")
    (hAk : impl.buffer? "Ak" = some ⟨"Ak", .mul "M4" "N", "K"⟩)
    (hscr : 3 * env "N" + 1 ≤ env "M4" * env "N")
    (hx : ∀ c i j, x.idx.eval κ (bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j) =
      x.idx.eval κ (bindVar env "col" c))
    (hy : ∀ c i j, y.idx.eval κ (bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j) =
      y.idx.eval κ (bindVar env "col" c)) :
    Safe impl κ (dotRowS cols x y z) env := by
  obtain ⟨h1, ⟨nb, hl⟩, -⟩ := h
  refine ⟨h1, ⟨nb, fun c hc => ?_⟩, trivial⟩
  obtain ⟨hv, ha, -⟩ := hl c hc
  obtain ⟨bx, bY⟩ := vecMat_ins hv
  have eN : ∀ c, bindVar env "col" c "N" = env "N" := by simp [bindVar]
  refine ⟨⟨nzi, fun k hk => ?_⟩, ⟨nci, fun i hi => ⟨ncj, fun j hj => ⟨?_, ?_, trivial⟩⟩⟩,
    ⟨nzi, fun k hk => ?_⟩, ha, trivial⟩
  · have hk' : k < 2 * env "N" := by simpa [Size.eval, bindVar] using hk
    obtain ⟨o0, o1⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar env "col" c) "zi" k) hAk
      (p := env "N" + k) (by simp [bindVar]; linarith) (r := akR "N" [("zi", 1)]) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    exact safe_word .minus WordSub.tm o0 o0 o1
  · have hi' : i < env "N" := by simpa [Size.eval, bindVar] using hi
    have hj' : j < env "N" := by simpa [Size.eval, bindVar] using hj
    obtain ⟨-, o1⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j)
      hAk (p := 3 * env "N") (by simp [bindVar]; linarith) (r := akR (.mul 3 "N") []) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    refine safe_word .times ShortMul.tm ?_ ?_ o1
    · exact shift_read nci ncj bY (Or.inl rfl) (hy c i j) (by simp [bindVar]) (by simp [bindVar])
        (by simpa [bindVar] using hi')
    · exact shift_read nci ncj bx (Or.inr rfl) (hx c i j) (by simp [bindVar]) (by simp [bindVar])
        (by simpa [bindVar] using hj')
  · have hi' : i < env "N" := by simpa [Size.eval, bindVar] using hi
    have hj' : j < env "N" := by simpa [Size.eval, bindVar] using hj
    obtain ⟨p0, p1⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j)
      hAk (p := env "N" + i + j) (by simp [bindVar]; linarith) (r := akR "N" [("ci", 1), ("cj", 1)]) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar]; ring)
    obtain ⟨q0, -⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j)
      hAk (p := 3 * env "N") (by simp [bindVar]; linarith) (r := akR (.mul 3 "N") []) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    exact safe_word .plus WordAdd.tm p0 q0 p1
  · have hk' : k < env "N" := by simpa [Size.eval, bindVar] using hk
    obtain ⟨a0, -⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar env "col" c) "zi" k) hAk
      (p := env "N" + k) (by simp [bindVar]; linarith) (r := akR "N" [("zi", 1)]) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    obtain ⟨b0, -⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar env "col" c) "zi" k) hAk
      (p := 2 * env "N" + k) (by simp [bindVar]; linarith) (r := akR (.mul 2 "N") [("zi", 1)]) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    obtain ⟨-, c1⟩ := scratch_ok (κ := κ) (e := bindVar (bindVar env "col" c) "zi" k) hAk
      (p := k) (by simp [bindVar]; linarith) (r := akR 0 [("zi", 1)]) rfl
      (by simp [akR, Index.eval, Size.eval, bindVar])
    exact safe_word .minus WordSub.tm a0 b0 c1

/-- **Safety of the short tensor rows** from the safety of `tensorRows`. -/
theorem safe_tensorRowsS_of {rows : Size} {x : Ref} {z : String} {env : String → ℕ}
    (h : Safe impl κ (tensorRows rows x z) env)
    (nzi : NoBufVar impl "zi") (nci : NoBufVar impl "ci") (ncj : NoBufVar impl "cj")
    (hAk : impl.buffer? "Ak" = some ⟨"Ak", .mul "M4" "N", "K"⟩)
    (hscr : 3 * env "N" + 1 ≤ env "M4" * env "N")
    (hx : ∀ r c i j, x.idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" i) "cj" j) =
      x.idx.eval κ (bindVar (bindVar env "row" r) "col" c)) :
    Safe impl κ (tensorRowsS rows x z) env := by
  obtain ⟨nb, hr⟩ := h
  refine ⟨nb, fun r hr' => safe_dotRowS_of (hr r hr') nzi nci ncj hAk
    (by simpa [bindVar] using hscr) (hx r) ?_⟩
  intro c i j
  simp [Index.eval, Size.eval, bindVar]

end Safety
end AdvancedCryptography.ExpLUT.Arch.ShortDot

namespace AdvancedCryptography.ExpLUT.Arch.ShortDot
open SigabaNeo SigabaNeo.Circuit

theorem noBufVar_zi (S : ℕ) : NoBufVar (explutCircuit S) "zi" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_ci (S : ℕ) : NoBufVar (explutCircuit S) "ci" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_cj (S : ℕ) : NoBufVar (explutCircuit S) "cj" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

theorem scratch_envG (S κ : ℕ) : 3 * envG S κ "N" + 1 ≤ envG S κ "M4" * envG S κ "N" := by
  rw [env_M4, envD_K, envD_N]
  have h1 := (Dim.dims S κ).hK
  have h2 := (Dim.dims S κ).N_pos
  nlinarith

end AdvancedCryptography.ExpLUT.Arch.ShortDot
