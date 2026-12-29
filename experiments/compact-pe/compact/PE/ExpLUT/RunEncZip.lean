import PE.ExpLUT.RunEncSchoolbook

/-!
# Streaming in-place arithmetic on the large encryption blocks

The two tensor subtractions use the first operand as the destination. All three
ciphertext additions use the second operand. A completed prefix never changes the
inputs for the next column, including at a nonzero ciphertext offset.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

def zipIndex : Index := ⟨0, [("col", "N")]⟩

def subColumns : Node := .loop "col" "CD"
  (Schoolbook.CoeffZip.ringNode true .big .big2 .big zipIndex zipIndex zipIndex)

def addColumns (sz : Size) (b : RB) (idx : Index) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode false b .ct .ct zipIndex idx idx)

private theorem upd_succ {α : Type} (f g : ℕ → α) (o c : ℕ) :
    upd (upd f o c g) (o + c) 1 (fun _ => g c) = upd f o (c + 1) g := by
  funext r
  rcases lt_trichotomy r (o + c) with h|h|h
  · rw [upd_lt h]
    simp [upd, h, show r < o + (c + 1) by omega]
  · subst r; simp [upd, Nat.add_assoc]
  · rw [upd_ge (by omega), upd_ge (by omega), upd_ge (by omega)]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {H : Handler m} {D : Dims} {κ S : ℕ} {s : Store} {σ : RB → ℕ → Rg D}
  {env : String → ℕ} {sz : Size} {n : ℕ}

private def columnPrefix (σ : RB → ℕ → Rg D) (b : RB) (o : ℕ) (f : ℕ → Rg D) (c : ℕ) :=
  Function.update σ b (upd (σ b) o c f)

private theorem out_columns {body : Node} {b : RB} {o : ℕ} {g : ℕ → Rg D}
    (hr : Rep D κ s σ) (hn : sz.eval κ env = n)
    (step : ∀ c < n, ∀ t, Rep D κ t (columnPrefix σ b o g c) →
      Out D κ S H body (bindVar env "col" c) t
        (Function.update (columnPrefix σ b o g c) b
          (upd (columnPrefix σ b o g c b) (o + c) 1 fun _ => g c))) :
    Out D κ S H (.loop "col" sz body) env s (Function.update σ b (upd (σ b) o n g)) := by
  let I := fun c t => Rep D κ t (columnPrefix σ b o g c) ∧
    ∀ x, (∀ a : RB, a.name ≠ x) → t.lookup x = s.lookup x
  have init : I 0 s := by
    have hz : upd (σ b) o 0 g = σ b := by funext r; simp [upd]
    exact ⟨by simpa only [columnPrefix, hz, Function.update_eq_self] using hr, fun _ _ => rfl⟩
  have hstep : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', Node.run (explutCircuit S) κ H body (bindVar env "col" c) t =
        pure t' ∧ I (c + 1) t' := by
    intro c hc t ht
    obtain ⟨u, hu, hr', hl⟩ := step c (hn ▸ hc) t ht.1
    simp only [columnPrefix, Function.update_self, Function.update_idem, upd_succ] at hr'
    exact ⟨u, hu, hr', fun x hx => (hl x hx).trans (ht.2 x hx)⟩
  obtain ⟨t, ht, hI⟩ := ex_loop init hstep
  rw [hn] at hI
  exact ⟨t, ht, hI⟩

variable (hH0 : H.coins 0 = pure [])

/-- Transform the helper row one ring at a time, keeping the outer loop's exponent. -/
def autColumns (sz : Size) (src dst : RB) (idx : Index) : Node :=
  .loop "col" sz (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", .pow2 "t", 0]
    [⟨src.name, idx⟩] [⟨dst.name, zipIndex⟩])

include hH0 in
theorem out_autColumns {src dst : RB} {idx : Index} {o W j : ℕ}
    (f : ℕ → Rg D) (hr : Rep D κ s σ) (hn : sz.eval κ env = n)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hW : env "W" = W) (hj : 2 ^ env "t" = j)
    (hi : ∀ c, idx.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hs : o + n ≤ src.len D κ) (hd : n ≤ dst.len D κ)
    (hf : ∀ r < n, σ src (o + r) = f r) :
    Out D κ S H (autColumns sz src dst idx) env s
      (Function.update σ dst (upd (σ dst) 0 n fun r => sigmaE D.N D.K W (expOf W j 0) (f r))) := by
  unfold autColumns
  refine out_columns hr hn ?_
  intro c hc t ht
  refine out_Aut (n := 1) (W := W) (j := j) (neg := 0) (b0 := src) (bo := dst)
    (o0 := o + c) (oo := 0 + c) hH0 (fun _ => f c) ht
    (by simp [pvOf, Size.eval, bindVar, hN, hK, hW, hj]) (by simp [bindVar, hK])
    (hi c) (by omega)
    (by simp [zipIndex, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]) (by omega) ?_
  intro r hr
  rw [show r = 0 by omega, Nat.add_zero, columnPrefix]
  -- Even for an aliased source, o + c lies beyond the written prefix.
  by_cases he : src = dst
  · subst src
    rw [Function.update_self, upd_ge (by omega)]
    exact hf c hc
  · rw [Function.update_of_ne he]
    exact hf c hc

include hH0 in
theorem out_subColumns (f g : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "CD" = CD D) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hf : ∀ r < CD D, σ .big (0 + r) = f r) (hg : ∀ r < CD D, σ .big2 (0 + r) = g r) :
    Out D κ S H subColumns env s
      (Function.update σ .big (upd (σ .big) 0 (CD D) fun r => f r - g r)) := by
  unfold subColumns
  refine out_columns hr (by exact hn) ?_
  intro c hc t ht
  have hi : ∀ u, zipIndex.eval κ (bindVar (bindVar env "col" c) "zi" u) = (0 + c) * D.N := by
    intro u; simp [zipIndex, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  refine Schoolbook.CoeffZip.out_ring true (a := .big) (b := .big2) (dst := .big)
    (p := 0+c) (q := 0+c) (r := 0+c) hH0 (f c) (g c) ht
    (by simp [bindVar, hN]) (by simp [bindVar, hK])
    hi (by simpa [RB.len] using hc) hi (by simpa [RB.len] using hc) hi
    (by simpa [RB.len] using hc) ?_ ?_
  · rw [columnPrefix, Function.update_self, upd_ge le_rfl]
    exact hf c hc
  · rw [columnPrefix, Function.update_of_ne (by decide : RB.big2 ≠ RB.big)]
    exact hg c hc

include hH0 in
theorem out_addColumns {b : RB} {idx : Index} {o : ℕ}
    (f g : ℕ → Rg D) (hr : Rep D κ s σ) (hn : sz.eval κ env = n)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c u, idx.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + c) * D.N)
    (hb : n ≤ b.len D κ) (ho : o + n ≤ RB.ct.len D κ) (hbc : b ≠ RB.ct)
    (hf : ∀ r < n, σ b (0 + r) = f r) (hg : ∀ r < n, σ .ct (o + r) = g r) :
    Out D κ S H (addColumns sz b idx) env s
      (Function.update σ .ct (upd (σ .ct) o n fun r => f r + g r)) := by
  unfold addColumns
  refine out_columns hr hn ?_
  intro c hc t ht
  refine Schoolbook.CoeffZip.out_ring false (a := b) (b := .ct) (dst := .ct)
    (p := 0+c) (q := o+c) (r := o+c) hH0 (f c) (g c) ht
    (by simp [bindVar, hN]) (by simp [bindVar, hK])
    (by intro u; simp [zipIndex, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
    (by omega) (hi c) (by omega) (hi c) (by omega) ?_ ?_
  · rw [columnPrefix, Function.update_of_ne hbc]
    exact hf c hc
  · rw [columnPrefix, Function.update_self, upd_ge le_rfl]
    exact hg c hc

/-- Subtract the prefix of `b` from a block of `a` and write it at the same offset in
`dst`. In-place subtraction is valid because each column reads beyond the written prefix. -/
def subAt (sz : Size) (a b dst : RB) (idx : Index) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode true a b dst idx zipIndex idx)

include hH0 in
theorem out_subAt {a b dst : RB} {idx : Index} {o : ℕ}
    (f g : ℕ → Rg D) (hr : Rep D κ s σ) (hn : sz.eval κ env = n)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c u, idx.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + c) * D.N)
    (ha : o + n ≤ a.len D κ) (hb : n ≤ b.len D κ) (hd : o + n ≤ dst.len D κ) (hbd : b ≠ dst)
    (hf : ∀ r < n, σ a (o + r) = f r) (hg : ∀ r < n, σ b (0 + r) = g r) :
    Out D κ S H (subAt sz a b dst idx) env s
      (Function.update σ dst (upd (σ dst) o n fun r => f r - g r)) := by
  unfold subAt
  refine out_columns hr hn ?_
  intro c hc t ht
  refine Schoolbook.CoeffZip.out_ring true (a := a) (b := b) (dst := dst)
    (p := o+c) (q := 0+c) (r := o+c) hH0 (f c) (g c) ht
    (by simp [bindVar, hN]) (by simp [bindVar, hK])
    (hi c) (by omega)
    (by intro u; simp [zipIndex, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
    (by omega) (hi c) (by omega) ?_ ?_
  · by_cases he : a = dst
    · subst a
      rw [columnPrefix, Function.update_self, upd_ge le_rfl]
      exact hf c hc
    · rw [columnPrefix, Function.update_of_ne he]
      exact hf c hc
  · rw [columnPrefix, Function.update_of_ne hbd]
    exact hg c hc

/-- In-place block subtraction `a[col] ← a[col] - b[col]` for `col < sz`, one coefficient
at a time. The destination overwrites the first operand. -/
def subInto (sz : Size) (a b : RB) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode true a b a zipIndex zipIndex zipIndex)

include hH0 in
/-- **In-place block subtraction**: only the first operand's prefix of `n` rings changes. -/
theorem out_subInto {a b : RB} (hab : b ≠ a) (f g : ℕ → Rg D)
    (hr : Rep D κ s σ) (hn : sz.eval κ env = n) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (ha : n ≤ a.len D κ) (hb : n ≤ b.len D κ)
    (hf : ∀ r < n, σ a (0 + r) = f r) (hg : ∀ r < n, σ b (0 + r) = g r) :
    Out D κ S H (subInto sz a b) env s
      (Function.update σ a (upd (σ a) 0 n fun r => f r - g r)) := by
  exact out_subAt (idx := zipIndex) (o := 0) (a := a) (b := b) (dst := a) hH0 f g hr hn hN hK
    (by intro c u; simp [zipIndex, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
    (by simpa using ha) hb (by simpa using ha) hab hf hg

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
theorem big_ge_C2 (D : Dims) (κ : ℕ) : C2 D ≤ RB.big.len D κ := by
  simp only [RB.len, C2, CD]
  have := D.hK
  have h : 2 * D.K * 1 ≤ 2 * D.K * (4 * D.K * D.K) := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

end AdvancedCryptography.ExpLUT.Arch.EncRun
