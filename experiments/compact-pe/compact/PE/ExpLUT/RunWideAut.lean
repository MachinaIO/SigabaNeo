import PE.ExpLUT.RunKeyGenComponent
import PE.ExpLUT.RunDecRing

/-! A scalar loop implementing the wide automorphisms in KeyGen and Dec.
The prefix invariant records the exact array written, even for in-place application.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Arch.WideAut

open SigabaNeo SigabaNeo.Circuit Cslib

def atK (x : String) : Ref := ⟨x, ⟨0, [("k", "N")]⟩⟩

noncomputable def step (x y : String) : Node :=
  .call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [atK x] [atK y]

noncomputable def tiles (d : Size) (x y : String) : Node :=
  .loop "k" d (step x y)

theorem offset (env : String → ℕ) (κ k : ℕ) (x : String) :
    (atK x).idx.eval κ (bindVar env "k" k) = k * env "N" := by
  simp [atK, Index.eval, Size.eval, bindVar, Nat.mul_comm]

theorem wr_next (a : Array ℕ) (u v : List ℕ) :
    wr (wr a 0 u) u.length v = wr a 0 (u ++ v) := by
  simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, List.toList_toArray,
    List.take_left, List.length_append]
  rw [← List.drop_drop (j := u.length) (i := v.length) (l := u ++ a.toList.drop u.length),
    List.drop_left, List.drop_drop]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {env : String → ℕ} {s : Store} {x y : String} {d : Size} {n N K W i : ℕ}

include hc in
theorem run (safe : Safe impl κ (tiles d x y) env) (hs : Fits impl κ env s)
    (hd : d.eval κ env = n) (hN : env "N" = N) (hK : env "K" = K)
    (hW : env "W" = W) (hi : env "i" = i)
    {a : Array ℕ} (ha : s.lookup y = some a) (hz : n * N ≤ a.size)
    {f : ℕ → RR N K} (hf : ∀ r < n, rv N K s x r = f r) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ y → t.lookup b = s.lookup b) ∧
      t.lookup y = some (wr a 0 (rlist N K n fun r => sigmaE N K W i (f r))))
      (Node.run impl κ H (tiles d x y) env s) := by
  let g := fun r => sigmaE N K W i (f r)
  let I := fun k (t : Store) => Fits impl κ env t ∧
    (∀ b, b ≠ y → t.lookup b = s.lookup b) ∧ t.lookup y = some (wr a 0 (rlist N K k g))
  obtain ⟨hvar, hbody⟩ := safe
  have init : I 0 s := by
    refine ⟨hs, fun _ _ => rfl, ?_⟩
    simp [ha, wr]
  suffices loop : Good NF (I (d.eval κ env)) (Node.run impl κ H (tiles d x y) env s) by
    rw [hd] at loop
    exact loop
  refine good_loop impl κ H NF (i := "k") (n := d) (b := step x y) I ?_ init
  intro k hk t ht
  obtain ⟨htf, keep, written⟩ := ht
  have hkn : k < n := hd ▸ hk
  have read : rv N K t x k = f k := by
    rw [← hf k hkn]
    by_cases he : x = y
    · subst x
      rw [rv_of_lookup written, rv_of_lookup ha]
      have hlen : (rlist N K k g).length = k * N := length_rlist_sf _ _ _ _
      have hbound := (Nat.mul_le_mul_right N hkn.le).trans hz
      simpa only [Nat.zero_mul, Nat.add_zero, zero_add, ite_eq_right (show ¬ (0 ≤ k ∧ k < k) by omega)]
        using (relems_wr (K := K) a 0 _ hlen (by simpa using hbound) k)
    · exact rv_congr (keep x he) k
  have hparams : ([1, "N", "K", "W", "i", 0] : List Size).map
      (·.eval κ (bindVar env "k" k)) = [1,N,K,W,i,0] := by
    simp [bindVar, Size.eval, hN, hK, hW, hi]
  have hidx (b : String) : (atK b).idx.eval κ (bindVar env "k" k) = k * N := by
    rw [offset, hN]
  have hcall : Safe impl κ (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0]
      [atK x] [atK y]) (bindVar env "k" k) := hbody k hk
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hcall
    ((fits_bindVar impl κ k hvar t).mpr htf) (Y := rcoefs N K (g k)) (fun cs => ?_))
  · rintro u ⟨huf, hkeep, hw⟩
    refine ⟨(fits_bindVar impl κ k hvar u).mp huf, fun b hb => (hkeep b hb).trans (keep b hb), ?_⟩
    have h := hw _ written
    rw [hidx, ← length_rlist_sf N K k g, wr_next, ← rlist_succ'] at h
    exact h
  · rw [hparams]
    show Aut.meaning _ ((Aut.inputs.zip _).map _) cs = _
    rw [reads_Aut]
    change [rlist N K 1 fun r => sigmaE N K W (expOf W i 0)
      (relems N K (rdRef κ t (bindVar env "k" k) (atK x) (1 * N)) r)] = _
    rw [rlist_succ' 0, rlist_zero', List.nil_append, relems_rdRef (hidx x) (r := 0) le_rfl]
    change [rcoefs N K (sigmaE N K W (expOf W i 0) (rv N K t x k))] = _
    rw [read, show expOf W i 0 = i by simp [expOf]]

include hc in
/-- KeyGen uses a prefix of the output for the public row. -/
theorem key (safe : Safe impl κ (tiles d x y) env) (hs : Fits impl κ env s)
    (hd : d.eval κ env = n) (hN : env "N" = N) (hK : env "K" = K)
    (hW : env "W" = W) (hi : env "i" = i) (hk : 0 < K)
    {l p : ℕ} {f g : ℕ → RR N K} (hx : HasR N K s x l f) (hy : HasR N K s y p g)
    (hl : n ≤ l) (hp : n ≤ p) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ y → t.lookup b = s.lookup b) ∧
      HasR N K t y p (patch g 0 n fun r => sigmaE N K W i (f r)))
      (Node.run impl κ H (tiles d x y) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hd hN hK hW hi
    (a := (rlist N K p g).toArray) hy (by simpa using Nat.mul_le_mul_right N hp)
    (f := f) (fun r hr => ?_))
  · rintro t ⟨ht, hkeep, hwrite⟩
    refine ⟨ht, hkeep, ?_⟩
    unfold HasR
    rw [hwrite, ← Nat.zero_mul N, wr_rlist g _ (show 0 + n ≤ p by omega), Nat.zero_mul]
  · rw [rv_of_lookup hx, List.toList_toArray, relems_rlist hk f (hr.trans_le hl)]

include hc in
/-- Dec rewrites sB in place. The original array may contain noncanonical words. -/
theorem inplace (safe : Safe impl κ (tiles d y y) env) (hs : Fits impl κ env s)
    (hd : d.eval κ env = n) (hN : env "N" = N) (hK : env "K" = K)
    (hW : env "W" = W) (hi : env "i" = i) (hk : 0 < K)
    {a : Array ℕ} (ha : s.lookup y = some a) (hz : n * N ≤ a.size) :
    Good NF (fun t => Fits impl κ env t ∧ RingOut N K s t y 0 n
      (fun r => sigmaE N K W (expOf W i 0) (rv N K s y (0 + r))))
      (Node.run impl κ H (tiles d y y) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hd hN hK hW hi ha hz
    (f := rv N K s y) (fun _ _ => rfl))
  rintro t ⟨ht, keep, hw⟩
  have h (r : ℕ) : rv N K t y r =
      if r < n then sigmaE N K W i (rv N K s y r) else rv N K s y r := by
    rw [rv_of_lookup hw]
    simpa [rv_of_lookup ha] using
      (relems_wr_rlist (n := n) hk a 0 (fun q => sigmaE N K W i (rv N K s y q))
        (by simpa using hz) r)
  refine ⟨ht, keep, fun r hr => ?_, fun p hp => ?_⟩
  · simp [h, hr, expOf]
  · rw [h, ite_eq_right (by omega)]

end AdvancedCryptography.ExpLUT.Arch.WideAut
