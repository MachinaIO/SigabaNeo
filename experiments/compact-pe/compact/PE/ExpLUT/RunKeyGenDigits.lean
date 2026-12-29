import PE.ExpLUT.RunKeyGenA3

/-!
# KeyGen digit decomposition in column order

Each call processes one ring of a two-row matrix. The destination grows by K
rings in the order used by the tensor products and public key products.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix

variable {D : Dims}

/-- A ring at row r and column c supplies a contiguous block of K digits. -/
theorem gvF_block (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (c : ℕ) {r i : ℕ} (hr : r < 2) (hi : i < D.K) :
    gvF A (c * (2 * D.K) + r * D.K + i) =
      binaryDigit (matF D A (r * (2 * D.K) + c)) i := by
  let y : Col D.K := (⟨r, hr⟩, ⟨i, hi⟩)
  rw [Nat.add_assoc]
  change gvF A (c * (2 * D.K) + ci y) = _
  rw [gvF, blk_mod, blk_div, blk_modK, ci_div]

/-- Appending one block leaves the unwritten suffix of the old array intact. -/
private theorem wr_digitBlock {N K : ℕ} (a : Array ℕ) (f : ℕ → RR N K) (q : ℕ) :
    wr (wr a 0 (rlist N K q f)) (q * N) (rlist N K K fun i => f (q + i)) =
      wr a 0 (rlist N K (q + K) f) := by
  simp only [wr, List.toList_toArray, List.take_zero, List.nil_append, Nat.zero_add,
    length_rlist_sf]
  rw [List.take_left' (by simp), ← List.drop_drop, List.drop_left' (by simp),
    List.drop_drop, Nat.add_mul, rlist_add]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- Execute both loops and recover the full gadget inverse, preserving the frame. -/
theorem digitRows_full {env : String → ℕ} {s : Store} {x z : String}
    (he : EnvA D κ env) (safe : Safe impl κ (digitRows x z) env)
    (hs : Fits impl κ env s) (sep : x ≠ z)
    (hsz : ∃ a, s.lookup z = some a ∧ a.size = 2 * D.K * (2 * D.K) * D.N)
    {A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)}
    (hx : HasR D.N D.K s x (4 * D.K) (matF D A)) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ z → t.lookup b = s.lookup b) ∧
      HasR D.N D.K t z (2 * D.K * (2 * D.K)) (gvF A))
      (Node.run impl κ H (digitRows x z) env s) := by
  obtain ⟨a, ha, hz⟩ := hsz
  let I := fun q t => Fits impl κ env t ∧ (∀ b, b ≠ z → t.lookup b = s.lookup b) ∧
    t.lookup z = some (wr a 0 (rlist D.N D.K q (gvF A)))
  have start : I (0 * (2 * D.K)) s := by
    refine ⟨hs, fun _ _ => rfl, ?_⟩
    simp [ha, wr]
  unfold digitRows
  refine good_mono NF ?_ (good_loop impl κ H NF (fun c => I (c * (2 * D.K))) ?_ start)
  · rintro t ⟨ht, kt, wt⟩
    refine ⟨ht, kt, ?_⟩
    rw [show Size.eval κ env "C2" = 2 * D.K from he.C2, wr_all _ _ (by simp [hz])] at wt
    exact wt
  intro c hc' t it
  obtain ⟨nc, bc⟩ := safe
  obtain ⟨nr, br⟩ := bc c hc'
  have hcol : c < 2 * D.K := by rw [← he.C2]; exact hc'
  rw [Nat.succ_mul c]
  refine good_loop impl κ H NF (n := 2) (env := bindVar env "gc" c)
    (fun r => I (c * (2 * D.K) + r * D.K)) ?_ (by simpa using it)
  rintro r hr u ⟨hu, ku, wu⟩
  have hrow : r < 2 := hr
  have fit := (fits_bindVar impl κ r nr u).mpr ((fits_bindVar impl κ c nc u).mpr hu)
  have hxu : HasR D.N D.K u x (4 * D.K) (matF D A) := (ku x sep).trans hx
  let e := bindVar (bindVar env "gc" c) "gr" r
  let q := c * (2 * D.K) + r * D.K
  have ix : Index.eval κ e ⟨0, [("gr",.mul "C2" "N"), ("gc","N")]⟩ =
      (r * (2 * D.K) + c) * D.N := by
    simp [Index.eval, e, bindVar, Size.eval, he.C2, he.N]; ring
  have iz : Index.eval κ e ⟨0, [("gc",.mul "C2" "N"), ("gr",.mul "K" "N")]⟩ =
      q * D.N := by
    simp [Index.eval, e, q, bindVar, Size.eval, he.C2, he.K, he.N]; ring
  have inBounds : r * (2 * D.K) + c + 1 ≤ 4 * D.K := by
    interval_cases r <;> omega
  refine good_mono NF ?_ (call1_vals impl κ H NF hc (br r hr) fit
    (Y := rlist D.N D.K D.K fun i => gvF A (q + i)) ?_)
  · rintro v ⟨hv, kv, wv⟩
    refine ⟨(fits_bindVar impl κ c nc v).mp ((fits_bindVar impl κ r nr v).mp hv),
      fun b hb => (kv b hb).trans (ku b hb), ?_⟩
    rw [wv _ wu, iz, wr_digitBlock, Nat.succ_mul r, ← Nat.add_assoc]
  · intro cs
    have ps : ([1, "N", "K"] : List Size).map (·.eval κ e) = [1, D.N, D.K] := by
      simp [e, Size.eval, bindVar, he.N, he.K]
    rw [ps, reads_GDec, rdRef_hasR (m := 1) hxu ix inBounds, meaning_GDec D.K_pos,
      Nat.one_mul]
    congr 1
    refine rlist_congr fun i hi => ?_
    rw [Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mod_eq_of_lt hi]
    exact (gvF_block A c hrow hi).symm

end AdvancedCryptography.ExpLUT.Arch.KGA
