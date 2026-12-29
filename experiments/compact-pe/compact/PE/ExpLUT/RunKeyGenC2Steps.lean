import PE.ExpLUT.RunKeyGenC2Math
import PE.ExpLUT.RunKeyGenTrapWords

/-!
# The run of the first loop of `keyMidC2`

* `call_full`, `call_patch`: a call with one output, as a function written over a buffer;
* `addRows_run`: the shift of a block, one `RAdd⟨1, N, K⟩` per ring;
* `Words.applyTrapW_run`, `applyTrap_run`: the trapdoor shift `σ_i(T) z_i` with word operations
  only (`σ_g` rounds by scatter/fold, then a short schoolbook product with the digits `z`);
* `body1_step`: one round of the first loop;
* `run_loop1`: after the first loop, `key` holds `assemble x z`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

section Calls

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- A call writing a whole buffer. -/
theorem call_full {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n : ℕ} {g : ℕ → RR N K} (hsz : ∃ a, s.lookup out.buf = some a ∧ a.size = n * N)
    (hidx : out.idx.eval κ env = 0)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K n g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n g) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  obtain ⟨a, ha, hz⟩ := hsz
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K n g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_full ha hz fun a' ha' => ?_⟩
  rw [hw a' ha', hidx]

include hc in
/-- A call writing a part of a buffer. -/
theorem call_patch {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o k : ℕ} {f g : ℕ → RR N K} (h0 : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hok : o + k ≤ n)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K k g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (patch f o k g)) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K k g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_wr h0 (fun a ha => ?_) hok⟩
  rw [hw a ha, hidx]

end Calls

theorem hasR_frame {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) (he : s'.lookup b = s.lookup b) : HasR N K s' b n f := by
  unfold HasR at *; rw [he, h]

theorem size_of_hasR {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) : ∃ a, s.lookup b = some a ∧ a.size = n * N :=
  ⟨_, h, by simp⟩

theorem blk_le {k n : ℕ} (hk : k < n) (B : ℕ) : k * B + B ≤ n * B :=
  calc k * B + B = (k + 1) * B := by ring
    _ ≤ n * B := Nat.mul_le_mul_right B hk

/-- `gk_step` on a buffer (stated over abstract dimensions, to keep the ring types apart from
the concrete ones). -/
theorem hasR_gk_step (D : Dims) (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D))
    (z : Samplers.ZI D → Rg D) (p : Samplers.PI D → Rg D) {k : ℕ} (hk : k < 2 ^ D.b)
    (sB : ℕ → RR D.N D.K)
    (hsB : ∀ w < D.mb, sB w = ∑ c ∈ Finset.range D.K,
      sigmaE D.N D.K (2 ^ D.b) k (trF D T (w * D.K + c)) * zF D z (k * D.K + c))
    {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (patch (patch (Gk D (assemble (p - realTrap T z) z) (assemble p 0) k)
        (k * (D.mb + D.K) + D.mb) D.K (fun c => zF D z (k * D.K + c)))
      (k * (D.mb + D.K)) D.mb
      (fun w => patch (Gk D (assemble (p - realTrap T z) z) (assemble p 0) k)
        (k * (D.mb + D.K) + D.mb) D.K (fun c => zF D z (k * D.K + c))
          (k * (D.mb + D.K) + w) + sB w))) :
    HasR D.N D.K s b n (Gk D (assemble (p - realTrap T z) z) (assemble p 0) (k + 1)) :=
  hasR_congr h fun r _ => gk_step D T z p hk sB hsB r

theorem patch_snoc {α : Type*} (f G : ℕ → α) (o j r : ℕ) :
    patch (patch f o j G) (o + j) 1 (fun _ => G j) r = patch f o (j + 1) G r := by
  by_cases h1 : r < o
  · rw [patch_out _ _ (Or.inl (by omega)), patch_out _ _ (Or.inl h1), patch_out _ _ (Or.inl h1)]
  by_cases h2 : r < o + j
  · rw [patch_out _ _ (Or.inl h2), patch_in _ _ (by omega) h2, patch_in _ _ (by omega) (by omega)]
  by_cases h3 : r = o + j
  · subst h3
    rw [patch_in _ _ le_rfl (by omega), patch_in _ _ (by omega) (by omega), Nat.add_sub_cancel_left]
  · rw [patch_out _ _ (Or.inr (by omega)), patch_out _ _ (Or.inr (by omega)),
      patch_out _ _ (Or.inr (by omega))]

/-! ### The first loop -/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
section Steps
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {N K M W i j k : ℕ} {E : String → ℕ}
variable {T z : ℕ → RR N K}

noncomputable def trapDot (W i : ℕ) (T z : ℕ → RR N K) (j k : ℕ) : RR N K :=
  ∑ c ∈ Finset.range k, sigmaE N K W i (T (j*K+c)) * z (i*K+c)

def TrapInv (impl : Implementation) (κ : ℕ) (E : String → ℕ) (s₀ : Store)
    (M W i : ℕ) (T z : ℕ → RR N K) (j : ℕ) (k : Option ℕ) (s : Store) : Prop :=
  Fits impl κ E s ∧
  (∀ b, b ≠ "sB" → s.lookup b = s₀.lookup b) ∧
  ∃ g, HasR N K s "sB" (M+K) g ∧ (∀ w < j, g w = trapDot W i T z w K) ∧
    ∀ l, k = some l → g j = trapDot W i T z j l

macro "trap_idx" : tactic => `(tactic| (
  simp (config := {decide := true}) only [rowRef, tmpRef, flatRef, Index.eval, Size.eval,
    List.map_cons, List.map_nil, List.sum_nil, List.sum_cons, bindVar, ite_true, ite_false,
    Nat.add_zero, Nat.zero_add]))

include hc in
/-- **The shift, ring by ring**: `addRows` adds the `M` rings of `sB` to the rings of `key` from
`i B`, exactly as `RAdd⟨M, N, K⟩` did. -/
theorem addRows_run {B : ℕ} (hn : E "N" = N) (hb : E "K" = K) (hm : E "mb" = M) (hB : E "BC" = B)
    (hi : E "i" = i) (hK : 0 < K) {n : ℕ} (hle : i * B + M ≤ n)
    {s : Store} {f g : ℕ → RR N K} (hkey : HasR N K s "key" n f)
    (hsB : HasR N K s "sB" (M + K) g)
    (hsafe : Safe impl κ addRows E) (hf : Fits impl κ E s) :
    Good NF (fun s' => Fits impl κ E s' ∧ (∀ c, c ≠ "key" → s'.lookup c = s.lookup c) ∧
      HasR N K s' "key" n (patch f (i * B) M (fun w => f (i * B + w) + g w)))
      (Node.run impl κ H addRows E s) := by
  have em : (Size.var "mb").eval κ E = M := hm
  refine good_mono NF ?_ (good_loop impl κ H NF (i := "j") (n := "mb") (b := addRow) (env := E)
    (s := s) (fun j s' => Fits impl κ E s' ∧ (∀ c, c ≠ "key" → s'.lookup c = s.lookup c) ∧
      HasR N K s' "key" n (patch f (i * B) j (fun w => f (i * B + w) + g w))) ?_ ?_)
  · rw [em]; exact fun _ h => h
  · intro j hj s' hs'
    obtain ⟨hf', hfr, hk'⟩ := hs'
    have hj' : j < M := em ▸ hj
    have hsB' := hasR_frame hsB (hfr "sB" (by decide))
    have ej : keyRowRef.idx.eval κ (bindVar E "j" j) = (i * B + j) * N := by
      simp (config := {decide := true}) only [keyRowRef, Index.eval, Size.eval, List.map_cons,
        List.map_nil, List.sum_nil, List.sum_cons, bindVar, ite_true, ite_false, Nat.add_zero,
        Nat.zero_add]
      rw [hi, hB, hn]; ring
    have er : ({ base := 0, terms := [("j", "N")] } : Index).eval κ (bindVar E "j" j) = j * N := by
      simp (config := {decide := true}) only [Index.eval, Size.eval, List.map_cons,
        List.map_nil, List.sum_nil, List.sum_cons, bindVar, ite_true, ite_false, Nat.add_zero,
        Nat.zero_add]
      rw [hn]; ring
    refine good_mono NF ?_ (call_patch impl κ H NF hc (hsafe.2 j hj)
      ((fits_bindVar impl κ j hsafe.1 s').mpr hf') hk' ej (k := 1)
      (g := fun _ => f (i * B + j) + g j) (by omega) ?_)
    · rintro s2 ⟨hf2, h2, hk2⟩
      refine ⟨(fits_bindVar impl κ j hsafe.1 s2).mp hf2, fun c hc => (h2 c hc).trans (hfr c hc),
        hasR_congr hk2 fun r _ => ?_⟩
      exact patch_snoc f (fun w => f (i * B + w) + g w) (i * B) j r
    · intro cs
      simp (config := {decide := true}) only [addRow, List.map_cons, List.map_nil, Size.eval,
        bindVar, ite_true, ite_false]
      rw [hn, hb]
      show RAdd.meaning _ ((RAdd.inputs.zip _).map _) cs = _
      rw [reads_RAdd, rdRef_hasR (m := 1) hk' ej (by omega),
        rdRef_hasR (m := 1) hsB' er (by omega), meaning_RAdd hK]
      congr 1
      refine rlist_congr fun r hr => ?_
      obtain rfl : r = 0 := by omega
      simp only [Nat.add_zero]
      rw [patch_out _ _ (Or.inr le_rfl)]
  · exact ⟨hf, fun _ _ => rfl, hasR_congr hkey fun r _ => (patch_out _ _ (by omega)).symm⟩

end Steps

/-! ### The trapdoor shift with word operations -/

namespace Words

open AdvancedCryptography.ExpLUT.Arch.EncRun Finset

variable {D : Dims}

section TrapRuns
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
set_option maxHeartbeats 1000000 in
/-- **One term of the trapdoor shift**, with the contract of `trapTerm_run`, for the short
gadget coordinates `z`. -/
theorem trapTermW_run {E : String → ℕ} {M W V i j k : ℕ} {T z : ℕ → Rg D}
    (he : EnvOK (D := D) E M W V) (hNM : V * W = D.N) (hK4 : 4 ≤ D.K)
    (hi : E "i" = i) (hj : E "j" = j) (hi' : i < W) (hj' : j < M) (hk : k < D.K)
    {s₀ s : Store} (hT : HasR D.N D.K s₀ "tr" (M * D.K) T)
    (hz : HasR D.N D.K s₀ "zk" (W * D.K) z) (hzs : cnorm (z (i * D.K + k)) ≤ 16)
    (hsafe : Safe impl κ trapTermW (bindVar E "k" k)) (hvar : NoBufVar impl "k")
    (hs : TrapInv impl κ E s₀ M W i T z j (some k) s) :
    Good NF (TrapInv impl κ E s₀ M W i T z j (some (k + 1)))
      (Node.run impl κ H trapTermW (bindVar E "k" k) s) := by
  obtain ⟨hf, hf0, f, hB, hprev, hacc⟩ := hs
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hsafe
  have he' := he.bind (x := "k") (by decide) k
  have hL : M + 4 ≤ M + D.K := by omega
  have hLN := Nat.mul_le_mul_right D.N hL
  rw [Nat.add_mul] at hLN
  have hjN : j * D.N + D.N ≤ M * D.N := by
    have := Nat.mul_le_mul_right D.N (show j + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; exact this
  have hfit := (fits_bindVar impl κ k hvar s).mpr hf
  rw [trapTermW, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  -- the copy
  have hT' := hasR_frame hT (hf0 "tr" (by decide))
  have eA : iM3.eval κ (bindVar E "k" k) = (M + 3) * D.N := by
    simp only [iM3]; w_idx; rw [he.mb, he.N]
  have eT : (flatRef "tr" "j").idx.eval κ (bindVar E "k" k) = (j * D.K + k) * D.N := by
    simp only [flatRef]; w_idx; rw [hj, he.K, he.N]; ring
  have eNs : (Size.var "N").eval κ (bindVar E "k" k) = 1 * D.N := by
    simp [Size.eval, he'.N]
  have hjk : j * D.K + k + 1 ≤ M * D.K := by
    have := Nat.mul_le_mul_right D.K (show j + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  refine good_bind NF (copy_vals impl κ H NF hc s1 hfit) fun t1 ⟨a1, a2, a3⟩ => ?_
  have hB1 := hasR_wr (m := 1) (o := M + 3) (g := fun _ => T (j * D.K + k)) hB (fun a ha => by
    rw [a3 a ha, eA, eNs, rdRef_hasR hT' eT (by omega)]
    congr 2) (by omega)
  set f1 := patch f (M + 3) 1 (fun _ => T (j * D.K + k)) with hf1
  -- the automorphism
  refine good_bind NF (autR_run impl κ H NF hc (i := i) he' hNM hL (by simp [bindVar, hi]) s2 a1 hB1)
    fun t2 ⟨b1, b2, g2, b3, b4, b5⟩ => ?_
  have hf13 : f1 (M + 3) = T (j * D.K + k) := by
    rw [hf1, patch_in _ _ (by omega) (by omega)]
  -- clear the scratch
  refine good_bind NF (clear3_run impl κ H NF hc he' hL s3 b1 b3) fun t3 ⟨c1, c2, c3⟩ => ?_
  set u3 : ℕ → ZMod D.q := fun p => if M * D.N ≤ p ∧ p < M * D.N + 3 * D.N then 0
    else Schoolbook.flat D g2 p with hu3
  -- the product
  have hzk3 : HasR D.N D.K t3 "zk" (W * D.K) z := by
    unfold HasR
    rw [c2 "zk" (by decide), b2 "zk" (by decide), a2 "zk" (by decide), hf0 "zk" (by decide)]
    exact hz
  have hzl : i * D.K + k < W * D.K := by
    have := Nat.mul_le_mul_right D.K (show i + 1 ≤ W by omega)
    rw [Nat.succ_mul] at this; omega
  let y := aut D.N ((1 + 2 * V) ^ i) (f1 (M + 3))
  refine good_bind NF (grid_run impl κ H NF hc (x := z (i * D.K + k)) (y := y) (i := i) (k := k) he' hL
    (by simp [bindVar, hi]) (by simp [bindVar]) hzl hzk3 rfl hzs
    (fun c hc' => by
      rw [hu3]; beta_reduce
      rw [if_neg (by lin), flat_ring g2 hc', b4])
    (fun p hp => by rw [hu3]; beta_reduce; rw [if_pos ⟨by omega, by omega⟩]) s4 c1 c3)
    fun t4 ⟨d1, d2, u4, d3, d4, d5⟩ => ?_
  have eM : ∀ z, iM.eval κ (bindVar (bindVar E "k" k) "zi" z) = M * D.N := fun z => by
    simp only [iM]; w_idx; rw [he.mb, he.N]
  have eM1 : ∀ z, iM1.eval κ (bindVar (bindVar E "k" k) "zi" z) = (M + 1) * D.N := fun z => by
    simp only [iM1]; w_idx; rw [he.mb, he.N]
  have eJ : ∀ z, iJ.eval κ (bindVar (bindVar E "k" k) "zi" z) = j * D.N := fun z => by
    simp only [iJ]; w_idx; rw [hj, he.N]; ring
  have eN : (Size.var "N").eval κ (bindVar E "k" k) = D.N := he'.N
  refine good_bind NF (zip_run impl κ H NF hc .minus (fun x y => x - y) minus_mean s5 d1 he'.K d3
    eM eM1 eM eN (by omega) (by lin) (by omega)
    (fun z' z h1 h2 => ⟨by omega, by lin⟩)) fun t5 ⟨e1, e2, e3⟩ => ?_
  refine good_mono NF ?_ (zip_run impl κ H NF hc .plus (fun x y => x + y) plus_mean s6 e1 he'.K e3
    eJ eM eJ eN (by omega) (by omega) (by omega)
    (fun z' z h1 h2 => ⟨by omega, by omega⟩))
  rintro t6 ⟨g1, g2', g3⟩
  rw [Schoolbook.flat_pack, Schoolbook.flat_pack] at g3
  set u5 := zipF (fun x y => x - y) u4 (M * D.N) ((M + 1) * D.N) (M * D.N) D.N with hu5
  -- the words of the rings below `M`
  have low : ∀ p, p < M * D.N → u5 p = Schoolbook.flat D f p := by
    intro p hp
    rw [hu5, zipF_out _ _ (by omega), d5 _ (Or.inl hp), hu3]
    beta_reduce
    rw [if_neg (by omega)]
    have hr : p / D.N < M := by
      rw [Nat.div_lt_iff_lt_mul D.N_pos]; exact hp
    simp only [Schoolbook.flat]
    rw [b5 _ (Or.inl hr), hf1, patch_out _ _ (Or.inl (by omega))]
  refine ⟨(fits_bindVar impl κ k hvar t6).mp g1, fun b hb =>
    (g2' b hb).trans ((e2 b hb).trans ((d2 b hb).trans ((c2 b hb).trans ((b2 b hb).trans
      ((a2 b hb).trans (hf0 b hb)))))), _, g3, ?_, ?_⟩
  · intro w hw
    refine (pack_ring _ (f w) w fun c hc' => ?_).trans (hprev w hw)
    have hwN : w * D.N + c < j * D.N := by
      have := Nat.mul_le_mul_right D.N (show w + 1 ≤ j by omega)
      rw [Nat.succ_mul] at this; omega
    rw [zipF_out _ _ (Or.inl hwN), low _ (by omega), flat_ring f hc']
  · intro l hl
    cases hl
    refine pack_ring _ _ j fun c hc' => ?_
    rw [zipF_in _ _ _ _ _ _ _ hc', low _ (by omega), flat_ring f hc', hacc k rfl, hu5,
      zipF_in _ _ _ _ _ _ _ hc', d4 _ (by omega),
      show (M + 1) * D.N + c = M * D.N + (c + D.N) by ring, d4 _ (by omega),
      ← Schoolbook.product (z (i * D.K + k)) y ⟨c, hc'⟩]
    simp only [trapDot, Finset.sum_range_succ]
    have hy : y = sigmaE D.N D.K W i (T (j * D.K + k)) := by
      simp only [y]; rw [hf13, sigma_eq hNM]
    rw [hy, mul_comm (z (i * D.K + k))]
    simp only [Schoolbook.coeff, hc', dite_true, Negacyclic.coeffs_add, Pi.add_apply]


include hc in
theorem trapRowW_run {E : String → ℕ} {M W V i j : ℕ} {T z : ℕ → Rg D}
    (he : EnvOK (D := D) E M W V) (hNM : V * W = D.N) (hK4 : 4 ≤ D.K)
    (hi : E "i" = i) (hi' : i < W) (hj : j < M)
    {s₀ s : Store} (hT : HasR D.N D.K s₀ "tr" (M * D.K) T) (hz : HasR D.N D.K s₀ "zk" (W * D.K) z)
    (hzs : ∀ c < D.K, cnorm (z (i * D.K + c)) ≤ 16)
    (hsafe : Safe impl κ trapRowW (bindVar E "j" j)) (hvar : NoBufVar impl "j")
    (hs : TrapInv impl κ E s₀ M W i T z j none s) :
    Good NF (TrapInv impl κ E s₀ M W i T z (j + 1) none)
      (Node.run impl κ H trapRowW (bindVar E "j" j) s) := by
  obtain ⟨hf, hf0, f, hB, hprev, -⟩ := hs
  obtain ⟨hclear, hloop, -⟩ := hsafe
  have hK : 0 < D.K := D.K_pos
  have ej : rowRef.idx.eval κ (bindVar E "j" j) = j * D.N := by
    simp only [rowRef]; w_idx; rw [he.N]; ring
  have eb : (Size.var "K").eval κ (bindVar E "j" j) = D.K := by simp [Size.eval, bindVar, he.K]
  have he1 := he.bind (x := "j") (by decide) j
  rw [trapRowW, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (call_patch impl κ H NF hc hclear ((fits_bindVar impl κ j hvar s).mpr hf)
    hB ej (k := 1) (g := fun _ => 0) (by omega) ?_) fun s1 ⟨hf1, h1, hB1⟩ => ?_
  · intro cs
    simp (config := {decide := true}) only [List.map_cons, List.map_nil, Size.eval, bindVar,
      ite_true, ite_false]
    rw [he.N, he.K]
    show RSub.meaning _ ((RSub.inputs.zip _).map _) cs = _
    rw [reads_RSub, rdRef_hasR (m := 1) hB ej (by omega), meaning_RSub hK]
    simp only [sub_self]
  refine good_mono NF ?_ (good_loop impl κ H NF (i := "k") (n := "K") (b := trapTermW)
    (env := bindVar E "j" j) (s := s1)
    (fun k => TrapInv impl κ (bindVar E "j" j) s₀ M W i T z j (some k)) ?_ ?_)
  · rw [eb]
    rintro s2 ⟨hf2, hfr, g, hg, hprev', hfin⟩
    refine ⟨(fits_bindVar impl κ j hvar s2).mp hf2, hfr, g, hg, ?_, by simp⟩
    intro w hw'
    by_cases hw : w = j
    · subst w; exact hfin _ rfl
    · exact hprev' w (by omega)
  · intro k hk s' hs'
    rw [eb] at hk
    exact trapTermW_run impl κ H NF hc he1 hNM hK4 (by simp [bindVar, hi]) (by simp [bindVar])
      hi' hj hk hT hz (hzs k hk) (hloop.2 k (eb ▸ hk)) hloop.1 hs'
  · refine ⟨hf1, fun b h => (h1 b h).trans (hf0 b h), _, hB1, ?_, ?_⟩
    · intro w hw'
      rw [patch_out _ _ (Or.inl hw'), hprev w hw']
    · intro l hl
      cases hl
      simp [patch, trapDot]

include hc in
theorem applyTrapW_run {E : String → ℕ} {M W V i : ℕ} {T z : ℕ → Rg D}
    (he : EnvOK (D := D) E M W V) (hNM : V * W = D.N) (hK4 : 4 ≤ D.K)
    (hi : E "i" = i) (hi' : i < W)
    {s : Store} {f : ℕ → Rg D} (hT : HasR D.N D.K s "tr" (M * D.K) T)
    (hz : HasR D.N D.K s "zk" (W * D.K) z) (hzs : ∀ c < D.K, cnorm (z (i * D.K + c)) ≤ 16)
    (hB : HasR D.N D.K s "sB" (M + D.K) f)
    (hsafe : Safe impl κ applyTrapW E) (hf : Fits impl κ E s) :
    Good NF (TrapInv impl κ E s M W i T z M none) (Node.run impl κ H applyTrapW E s) := by
  have em : (Size.var "mb").eval κ E = M := he.mb
  refine good_mono NF ?_ (good_loop impl κ H NF (i := "j") (n := "mb") (b := trapRowW)
    (env := E) (s := s) (fun j => TrapInv impl κ E s M W i T z j none) ?_ ?_)
  · rw [em]; exact fun _ h => h
  · intro j hj s' hs'
    exact trapRowW_run impl κ H NF hc he hNM hK4 hi hi' (em ▸ hj) hT hz hzs
      (hsafe.2 j hj) hsafe.1 hs'
  · exact ⟨hf, fun _ _ => rfl, f, hB, by simp, by simp⟩


end TrapRuns

theorem zF_short (y : Fin (setting D).E.W → Rg D) (q : ℕ) : cnorm (zF D (Samplers.decK D y) q) ≤ 16 := by
  unfold zF
  split_ifs
  · exact (cnorm_binaryDigit_le _ _).trans (by decide)
  · rw [cnorm_zero]; decide

end Words

section TrapAlias
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The trapdoor shift** `sB[j] = Σ_k σ_{g^i}(T_{j K + k}) z_{i K + k}` for every `j < m̄`
(`Words.applyTrapW_run`), for short `z`. -/
theorem applyTrap_run {D : Dims} {E : String → ℕ} {M W V i : ℕ} {T z : ℕ → Rg D}
    (he : Words.EnvOK (D := D) E M W V) (hNM : V * W = D.N) (hK4 : 4 ≤ D.K)
    (hi : E "i" = i) (hi' : i < W)
    {s : Store} {f : ℕ → Rg D} (hT : HasR D.N D.K s "tr" (M * D.K) T)
    (hz : HasR D.N D.K s "zk" (W * D.K) z) (hzs : ∀ c < D.K, cnorm (z (i * D.K + c)) ≤ 16)
    (hB : HasR D.N D.K s "sB" (M + D.K) f)
    (hsafe : Safe impl κ applyTrap E) (hf : Fits impl κ E s) :
    Good NF (TrapInv impl κ E s M W i T z M none) (Node.run impl κ H applyTrap E s) :=
  Words.applyTrapW_run impl κ H NF hc he hNM hK4 hi hi' hT hz hzs hB hsafe hf

end TrapAlias


section Loop1

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ))

/-- The invariant of the first loop after `k` rounds, from the store `s0`. -/
def I1 (s0 : Store) (k : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧
  (∀ c, c ≠ "key" → c ≠ "sT" → c ≠ "sB" → s.lookup c = s0.lookup c) ∧
  HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC")
    (Gk (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))
      (assemble p 0) k) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sB" (envG S κ "BC") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sT" (envG S κ "Tn") g)

include hc in
/-- **One round of the first loop.** -/
theorem body1_step (s0 : Store)
    (htr : HasR (dims S κ).N (dims S κ).K s0 "tr" (envG S κ "Tn") (trF (dims S κ) msk.T))
    (hzk : HasR (dims S κ).N (dims S κ).K s0 "zk" (envG S κ "W" * envG S κ "K")
      (zF (dims S κ) (zOf S κ msk F p)))
    (hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body1) (envG S κ))
    (k : ℕ) (hk : k < envG S κ "W") (s : Store) (hI : I1 S κ msk F p s0 k s) :
    Good NF (I1 S κ msk F p s0 (k + 1))
      (Node.run (explutCircuit S) κ H body1 (bindVar (envG S κ) "i" k) s) := by
  obtain ⟨hfit, hfr, hkey, ⟨gB, hB⟩, ⟨gT, hT⟩⟩ := hI
  have hsb : Safe (explutCircuit S) κ body1 (bindVar (envG S κ) "i" k) := hsafe.2 k hk
  obtain ⟨hs1, hs2, hs4, -⟩ := hsb
  have hN := envD_N S κ
  have hK := envD_K S κ
  have hmb := envD_mb S κ
  have hW := envD_W S κ
  have hBC := hBC S κ
  have hTn := hTn S κ
  have hKC := hKC S κ
  rw [hW] at hk
  have htr' := hasR_frame htr (hfr "tr" (by decide) (by decide) (by decide))
  have hzk' := hasR_frame hzk (hfr "zk" (by decide) (by decide) (by decide))
  rw [hTn] at htr' hT
  rw [hW, hK] at hzk'
  rw [hBC] at hB
  rw [hKC] at hkey
  have hbk := blk_le hk ((dims S κ).mb + (dims S κ).K)
  have hbz := blk_le hk (dims S κ).K
  have hfit' := (fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s).mpr hfit
  have e1 : ({ base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * ((dims S κ).mb + (dims S κ).K) + (dims S κ).mb) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hmb, hBC]
    ring
  have e2 : ({ base := 0, terms := [("i", (.mul "K" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * (dims S κ).K) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hK]
    ring
  have e3 : (Size.mul "K" "N").eval κ (bindVar (envG S κ) "i" k) = (dims S κ).K * (dims S κ).N := by
    simp only [Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK]
  rw [body1, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (copy_vals (explutCircuit S) κ H NF hc hs1 hfit') fun s1 ⟨hf1, hk1, hw1⟩ => ?_
  have hkey1 := hasR_wr (m := (dims S κ).K) hkey (fun a ha => by
    rw [hw1 a ha, e1, e3, rdRef_hasR hzk' e2 hbz]) (by omega)
  have hK0 := (dims S κ).K_pos
  have htr1 := hasR_frame htr' (hk1 "tr" (by decide))
  have hzk1 := hasR_frame hzk' (hk1 "zk" (by decide))
  have hB1 := hasR_frame hB (hk1 "sB" (by decide))
  refine good_bind NF (applyTrap_run (explutCircuit S) κ H NF hc
    (E := bindVar (envG S κ) "i" k) (Words.envOK_G S κ k) (EncRun.envE_NW S κ)
    (Words.four_le_K S κ) rfl hk htr1 hzk1 (fun c _ => Words.zF_short _ _) hB1 hs2 hf1)
    fun s3 h3 => ?_
  obtain ⟨hf3, hk3, b3, hsB3, hb3, -⟩ := h3
  have hkey3 := hasR_frame hkey1 (hk3 "key" (by decide))
  refine good_mono NF ?_ (addRows_run (explutCircuit S) κ H NF hc
    (E := bindVar (envG S κ) "i" k) (i := k) hN hK hmb hBC rfl hK0 (by omega) hkey3 hsB3 hs4 hf3)
  rintro s4 ⟨hf4, hk4, hkey4⟩
  refine ⟨(fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s4).mp hf4, fun c h1 h2 h3 => ?_, ?_,
    ⟨_, by rw [hBC]; exact hasR_frame hsB3 (hk4 "sB" (by decide))⟩,
    ⟨_, by rw [hTn]; exact hasR_frame hT ((hk4 "sT" (by decide)).trans
      ((hk3 "sT" (by decide)).trans (hk1 "sT" (by decide))))⟩⟩
  · rw [hk4 c h1, hk3 c h3, hk1 c h1, hfr c h1 h2 h3]
  · rw [hKC]
    exact hasR_gk_step (dims S κ) msk.T (zOf S κ msk F p) p hk b3 hb3 hkey4

include hc in
/-- **The first loop**: `key` holds `assemble x z`, with `x = p − T z`. -/
theorem run_loop1 (s0 : Store) (hpre : PreC2 S κ msk F p s0) :
    Good NF (fun s => Fits (explutCircuit S) κ (envG S κ) s ∧
        (∀ c, c ≠ "key" → c ≠ "sT" → c ≠ "sB" → s.lookup c = s0.lookup c) ∧
        HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC")
          (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))))
      (Node.run (explutCircuit S) κ H (.loop "i" "W" body1) (envG S κ) s0) := by
  obtain ⟨hfit, -, htr, hkey, hzk, hsB, hsT⟩ := hpre
  have hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body1) (envG S κ) := by
    have := safe_C2 S κ
    rw [keyMidC2_eq] at this
    exact this.1
  refine good_mono NF ?_ (good_loop (explutCircuit S) κ H NF (I1 S κ msk F p s0)
    (fun k hk s hs => body1_step S κ H NF hc msk F p s0 htr hzk hsafe k hk s hs)
    ⟨hfit, fun _ _ _ _ => rfl, hasR_gk_zero (dims S κ) hkey, hsB, hsT⟩)
  rintro s ⟨h1, h2, h3, -, -⟩
  refine ⟨h1, h2, ?_⟩
  have e : (Size.var "W").eval κ (envG S κ) = 2 ^ (dims S κ).b := envD_W S κ
  rw [e] at h3
  exact hasR_gk_last (dims S κ) msk.T (zOf S κ msk F p) p h3

end Loop1

end AdvancedCryptography.ExpLUT.Arch.KGC2
