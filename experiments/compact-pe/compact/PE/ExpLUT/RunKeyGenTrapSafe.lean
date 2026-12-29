import PE.ExpLUT.RunStepEnv
import PE.ExpLUT.RunEncAutScatter
import PE.ExpLUT.RunEncBody

/-!
# Safety of the word-level trapdoor term of `keyGen`

`safe_trapTermW`: every call of `KGC2.Words.trapTermW` (the word-level trapdoor shift term) is
in bounds; `sf_safe_trap` is `sf_safe` closing the abstracted term with `safe_trapTermW_T`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2.Words

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch Finset
open AdvancedCryptography.ExpLUT.Arch.EncRun

variable {D : Dims}

theorem eval_plusZ (i : Index) (κ : ℕ) (env : String → ℕ) :
    (plusZ i).eval κ env = i.eval κ env + env "zi" := by
  simp [plusZ, Index.eval, Size.eval, List.map_append, List.sum_append, Nat.add_assoc]

macro "lin" : tactic => `(tactic| ((try simp only [Nat.add_mul, Nat.one_mul] at *) <;> omega))

macro "w_idx" : tactic => `(tactic| (
  simp (config := {decide := true}) only [Index.eval, Size.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, bindVar, ite_true, ite_false, Nat.add_zero, Nat.zero_add,
    Nat.mul_one, Nat.one_mul, plusZ, List.cons_append, List.nil_append]))

/-- The environment facts of the trap term. -/
structure EnvOK (env : String → ℕ) (M W V : ℕ) : Prop where
  K : env "K" = D.K
  N : env "N" = D.N
  mb : env "mb" = M
  W : env "W" = W
  NW : env "NW" = V

theorem EnvOK.bind {env : String → ℕ} {M W V : ℕ} (h : EnvOK (D := D) env M W V) {x : String}
    (hx : x ∉ ["K", "N", "mb", "W", "NW"]) (k : ℕ) : EnvOK (D := D) (bindVar env x k) M W V := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  exact ⟨by simp [bindVar, Ne.symm h1, h.K], by simp [bindVar, Ne.symm h2, h.N],
    by simp [bindVar, Ne.symm h3, h.mb], by simp [bindVar, Ne.symm h4, h.W],
    by simp [bindVar, Ne.symm h5, h.NW]⟩

/-! ### Safety of the word-level nodes -/

section Safety

variable (impl : Implementation) (κ : ℕ)

theorem outShape_short (o : Short.Op) (K : ℕ) : OutShape (Short.component o) [K] :=
  outShape_one _ _ _ rfl (fun xs _ => [Short.value o (par [K] 0) ((port xs 0).getD 0 0)
      ((port xs 1).getD 0 0)]) (fun _ _ => rfl)
    (fun _ _ => by simp [Short.component, Component.env, pt, Size.eval, par])
    (fun _ _ y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      simpa [Short.component, Component.env, pt, Size.eval, par] using Short.value_lt o K _ _)

/-- A word operation reading and writing one element of `K`-bit buffers is safe. -/
theorem safe_word (o : Short.Op) (imp : Impl (Short.component o)) {env : String → ℕ} {r0 r1 ro : Ref}
    {L0 L1 Lo : Size}
    (h0 : impl.buffer? r0.buf = some ⟨r0.buf, L0, "K"⟩) (l0 : r0.idx.eval κ env + 1 ≤ L0.eval κ env)
    (h1 : impl.buffer? r1.buf = some ⟨r1.buf, L1, "K"⟩) (l1 : r1.idx.eval κ env + 1 ≤ L1.eval κ env)
    (ho : impl.buffer? ro.buf = some ⟨ro.buf, Lo, "K"⟩) (lo : ro.idx.eval κ env + 1 ≤ Lo.eval κ env) :
    Safe impl κ (.call ⟨Short.component o, imp⟩ ["K"] [r0, r1] [ro]) env := by
  have eK : ((Short.component o).env ((["K"] : List Size).map (·.eval κ env))) "K" = env "K" :=
    Short.env_K o _
  refine ⟨rfl, rfl, ?_, fun _ => rfl, outShape_short o _, ?_⟩
  · intro q hq
    simp only [Short.component, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [InOK, h0, bufOK_some]
      exact ⟨l0, by simp only [Size.eval]; rw [eK]⟩
    · simp only [InOK, h1, bufOK_some]
      exact ⟨l1, by simp only [Size.eval]; rw [eK]⟩
  · intro q hq
    simp only [Short.component, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    subst hq
    simp only [OutOK, ho, bufOK_some]
    exact ⟨lo, by simp only [Size.eval]; rw [eK]⟩

theorem safe_zip (o : Short.Op) (imp : Impl (Short.component o)) {env : String → ℕ} {i0 i1 io : Index}
    {n : Size} {p0 p1 po c Lb : ℕ}
    (hsB : impl.buffer? "sB" = some ⟨"sB", .mul "BC" "N", "K"⟩) (hv : NoBufVar impl "zi")
    (hL : ∀ z, (Size.mul "BC" "N").eval κ (bindVar env "zi" z) = Lb)
    (e0 : ∀ z, i0.eval κ (bindVar env "zi" z) = p0) (e1 : ∀ z, i1.eval κ (bindVar env "zi" z) = p1)
    (eo : ∀ z, io.eval κ (bindVar env "zi" z) = po) (hn : n.eval κ env = c)
    (b0 : p0 + c ≤ Lb) (b1 : p1 + c ≤ Lb) (bo : po + c ≤ Lb) :
    Safe impl κ (zipW o imp "sB" i0 i1 io n) env := by
  refine ⟨hv, fun z hz => ?_⟩
  rw [hn] at hz
  have ez : bindVar env "zi" z "zi" = z := by simp [bindVar]
  exact safe_word impl κ o imp hsB (by rw [eval_plusZ, e0, ez, hL]; omega)
    hsB (by rw [eval_plusZ, e1, ez, hL]; omega) hsB (by rw [eval_plusZ, eo, ez, hL]; omega)

/-- The buffers the trapdoor shift touches. -/
structure BufsOK : Prop where
  sB : impl.buffer? "sB" = some ⟨"sB", .mul "BC" "N", "K"⟩
  zk : impl.buffer? "zk" = some ⟨"zk", .mul (.mul "W" "K") "N", "K"⟩
  tr : impl.buffer? "tr" = some ⟨"tr", .mul "Tn" "N", "K"⟩
  it : NoBufVar impl "it"
  zi : NoBufVar impl "zi"
  r : NoBufVar impl "r"
  h : NoBufVar impl "h"
  ci : NoBufVar impl "ci"
  cj : NoBufVar impl "cj"

set_option maxHeartbeats 1000000 in
/-- **The trapdoor term is safe** at every `i < W`, `j < m̄`, `k < K`. -/
theorem safe_trapTermW (hb : BufsOK impl) {E : String → ℕ} {M W V i j k : ℕ}
    (he : EnvOK (D := D) E M W V) (hNM : V * W = D.N) (hK4 : 4 ≤ D.K)
    (hBC : E "BC" = M + D.K) (hTn : E "Tn" = M * D.K)
    (hi : E "i" = i) (hj : E "j" = j) (hk : E "k" = k) (hi' : i < W) (hj' : j < M)
    (hk' : k < D.K) : Safe impl κ trapTermW E := by
  have hLN : 4 * D.N ≤ D.K * D.N := Nat.mul_le_mul_right _ hK4
  have hjN : j * D.N + D.N ≤ M * D.N := by
    have := Nat.mul_le_mul_right D.N (show j + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; exact this
  have hLb : ∀ env : String → ℕ, env "BC" = M + D.K → env "N" = D.N →
      (Size.mul "BC" "N").eval κ env = M * D.N + D.K * D.N := fun env h1 h2 => by
    simp only [Size.eval]; rw [h1, h2, Nat.add_mul]
  have zL : ∀ (env : String → ℕ), EnvOK (D := D) env M W V → env "BC" = M + D.K →
      ∀ z, (Size.mul "BC" "N").eval κ (bindVar env "zi" z) = M * D.N + D.K * D.N :=
    fun env h1 h2 z => hLb _ (by simp [bindVar, h2]) (by simp [bindVar, h1.N])
  have eM : ∀ (env : String → ℕ), EnvOK (D := D) env M W V →
      ∀ z, iM.eval κ (bindVar env "zi" z) = M * D.N := fun env h z => by
    simp only [iM]; w_idx; rw [h.mb, h.N]
  have eM1 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V →
      ∀ z, iM1.eval κ (bindVar env "zi" z) = (M + 1) * D.N := fun env h z => by
    simp only [iM1]; w_idx; rw [h.mb, h.N]
  have eM2 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V →
      ∀ z, iM2.eval κ (bindVar env "zi" z) = (M + 2) * D.N := fun env h z => by
    simp only [iM2]; w_idx; rw [h.mb, h.N]
  have eM3 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V →
      ∀ z, iM3.eval κ (bindVar env "zi" z) = (M + 3) * D.N := fun env h z => by
    simp only [iM3]; w_idx; rw [h.mb, h.N]
  have c3 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V → env "BC" = M + D.K →
      Safe impl κ clear3 env := fun env h h2 =>
    safe_zip impl κ .minus _ hb.sB hb.zi (zL env h h2) (eM env h) (eM env h) (eM env h)
      (c := 3 * D.N) (by simp [Size.eval, h.N]) (by omega) (by omega) (by omega)
  have f1 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V → env "BC" = M + D.K →
      Safe impl κ fold1 env := fun env h h2 =>
    safe_zip impl κ .minus _ hb.sB hb.zi (zL env h h2) (eM env h) (eM1 env h) (eM env h)
      (c := D.N) h.N (by omega) (by lin) (by omega)
  have f2 : ∀ (env : String → ℕ), EnvOK (D := D) env M W V → env "BC" = M + D.K →
      Safe impl κ fold2 env := fun env h h2 =>
    safe_zip impl κ .plus _ hb.sB hb.zi (zL env h h2) (eM env h) (eM2 env h) (eM3 env h)
      (c := D.N) h.N (by omega) (by lin) (by lin)
  have he3 : ∀ it, EnvOK (D := D) (bindVar E "it" it) M W V := fun it => he.bind (by decide) it
  have hBC3 : ∀ it, bindVar E "it" it "BC" = M + D.K := fun it => by simp [bindVar, hBC]
  show Safe impl κ copyA E ∧ ((NoBufVar impl "it" ∧ ∀ it < (Size.var "i").eval κ E,
      (Safe impl κ clear3 (bindVar E "it" it) ∧ (Safe impl κ scatW (bindVar E "it" it) ∧
      (Safe impl κ fold1 (bindVar E "it" it) ∧ (Safe impl κ fold2 (bindVar E "it" it) ∧ True))))) ∧
      (Safe impl κ clear3 E ∧ (Safe impl κ gridW E ∧ (Safe impl κ fold1 E ∧
      (Safe impl κ accJ E ∧ True)))))
  refine ⟨?_, ⟨hb.it, fun it _ => ⟨c3 _ (he3 it) (hBC3 it), ?_, f1 _ (he3 it) (hBC3 it),
    f2 _ (he3 it) (hBC3 it), trivial⟩⟩, c3 E he hBC, ?_, f1 E he hBC, ?_, trivial⟩
  · -- the copy
    show MoveOK impl κ E (flatRef "tr" "j") ⟨"sB", iM3⟩ ((Size.var "N").eval κ E)
    have eT : (flatRef "tr" "j").idx.eval κ E = (j * D.K + k) * D.N := by
      simp only [flatRef]; w_idx; rw [hj, hk, he.K, he.N]; ring
    have eA : iM3.eval κ E = (M + 3) * D.N := by simp only [iM3]; w_idx; rw [he.mb, he.N]
    have hjk : (j * D.K + k + 1) * D.N ≤ M * D.K * D.N := by
      apply Nat.mul_le_mul_right
      have := Nat.mul_le_mul_right D.K (show j + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega
    have htr' : impl.buffer? (flatRef "tr" "j").buf = some ⟨"tr", .mul "Tn" "N", "K"⟩ := hb.tr
    unfold MoveOK
    rw [htr', bufOK_some]
    show BufOK _ (impl.buffer? "sB")
    rw [hb.sB, bufOK_some]
    refine ⟨?_, ?_, le_rfl⟩
    · rw [eT]; simp only [Size.eval]; rw [hTn, he.N]; rw [Nat.add_mul, Nat.one_mul] at hjk; exact hjk
    · rw [eA]; simp only [Size.eval]; rw [hBC, he.N]; lin
  · -- the scatter
    have heit := he3 it
    show NoBufVar impl "r" ∧ ∀ r < (Size.var "W").eval κ (bindVar E "it" it),
      NoBufVar impl "h" ∧ ∀ h < (Size.var "NW").eval κ (bindVar (bindVar E "it" it) "r" r),
        Safe impl κ scCell (bindVar (bindVar (bindVar E "it" it) "r" r) "h" h)
    refine ⟨hb.r, fun r hr => ⟨hb.h, fun h hh => ?_⟩⟩
    have hr' : r < W := by simpa [Size.eval, heit.W] using hr
    have hh' : h < V := by simpa [Size.eval, bindVar, he.NW] using hh
    obtain ⟨hpl, hpo⟩ := AutScatter.pos_lt (D := D) hNM hh' hr'
    have he2 := (heit.bind (x := "r") (by decide) r).bind (x := "h") (by decide) h
    have hBC2 : bindVar (bindVar (bindVar E "it" it) "r" r) "h" h "BC" = M + D.K := by
      simp [bindVar, hBC]
    have es : sIdx.eval κ (bindVar (bindVar (bindVar E "it" it) "r" r) "h" h) =
        M * D.N + AutScatter.pos W V h r := by
      simp only [sIdx]; w_idx; rw [he.mb, he.N, he.W, he.NW]; unfold AutScatter.pos; ring
    have ea : aIdx.eval κ (bindVar (bindVar (bindVar E "it" it) "r" r) "h" h) =
        (M + 3) * D.N + (h * W + r) := by
      simp only [aIdx]; w_idx; rw [he.mb, he.N, he.W]; ring
    have hL2 := hLb _ hBC2 he2.N
    exact safe_word impl κ .plus _ hb.sB (by rw [es, hL2]; omega) hb.sB (by rw [ea, hL2]; lin)
      hb.sB (by rw [es, hL2]; omega)
  · -- the grid
    show NoBufVar impl "ci" ∧ ∀ ci < (Size.var "N").eval κ E,
      NoBufVar impl "cj" ∧ ∀ cj < (Size.var "N").eval κ (bindVar E "ci" ci),
        Safe impl κ gCell (bindVar (bindVar E "ci" ci) "cj" cj)
    refine ⟨hb.ci, fun ci hci => ⟨hb.cj, fun cj hcj => ?_⟩⟩
    have hci' : ci < D.N := by simpa [Size.eval, he.N] using hci
    have hcj' : cj < D.N := by simpa [Size.eval, bindVar, he.N] using hcj
    have he2 := (he.bind (x := "ci") (by decide) ci).bind (x := "cj") (by decide) cj
    have hBC2 : bindVar (bindVar E "ci" ci) "cj" cj "BC" = M + D.K := by simp [bindVar, hBC]
    have hL2 := hLb _ hBC2 he2.N
    have ez : zIdx.eval κ (bindVar (bindVar E "ci" ci) "cj" cj) = (i * D.K + k) * D.N + ci := by
      simp only [zIdx]; w_idx; rw [he.K, he.N, hi, hk]; ring
    have ey : yIdx.eval κ (bindVar (bindVar E "ci" ci) "cj" cj) = (M + 3) * D.N + cj := by
      simp only [yIdx]; w_idx; rw [he.mb, he.N]
    have e2 : iM2.eval κ (bindVar (bindVar E "ci" ci) "cj" cj) = (M + 2) * D.N := by
      simp only [iM2]; w_idx; rw [he.mb, he.N]
    have ec : cIdx.eval κ (bindVar (bindVar E "ci" ci) "cj" cj) = M * D.N + (ci + cj) := by
      simp only [cIdx]; w_idx; rw [he.mb, he.N]
    have hzb : (i * D.K + k) * D.N + ci + 1 ≤ W * D.K * D.N := by
      have h1 := Nat.mul_le_mul_right D.K (show i + 1 ≤ W by omega)
      rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right D.N (show i * D.K + k + 1 ≤ W * D.K by omega)
      rw [Nat.succ_mul] at h2; omega
    have hzL : (Size.mul (.mul "W" "K") "N").eval κ (bindVar (bindVar E "ci" ci) "cj" cj) =
        W * D.K * D.N := by
      simp only [Size.eval]; rw [he2.W, he2.K, he2.N]
    show Safe impl κ (.call ⟨ShortMul, ShortMul.tm⟩ ["K"] [⟨"zk", zIdx⟩, ⟨"sB", yIdx⟩] [⟨"sB", iM2⟩])
      (bindVar (bindVar E "ci" ci) "cj" cj) ∧ (Safe impl κ (.call ⟨WordAdd, WordAdd.tm⟩ ["K"]
      [⟨"sB", cIdx⟩, ⟨"sB", iM2⟩] [⟨"sB", cIdx⟩]) (bindVar (bindVar E "ci" ci) "cj" cj) ∧ True)
    refine ⟨safe_word impl κ .times _ hb.zk (by rw [ez, hzL]; exact hzb) hb.sB
      (by rw [ey, hL2]; lin) hb.sB (by rw [e2, hL2]; lin), safe_word impl κ .plus _ hb.sB
      (by rw [ec, hL2]; omega) hb.sB (by rw [e2, hL2]; lin) hb.sB (by rw [ec, hL2]; omega), trivial⟩
  · -- the accumulation into ring `j`
    have eJ : ∀ z, iJ.eval κ (bindVar E "zi" z) = j * D.N := fun z => by
      simp only [iJ]; w_idx; rw [hj, he.N]; ring
    exact safe_zip impl κ .plus _ hb.sB hb.zi (zL E he hBC) eJ (eM E he) eJ (c := D.N) he.N
      (by omega) (by omega) (by omega)

end Safety

theorem four_le_K (S κ : ℕ) : 4 ≤ (dims S κ).K := by
  have := Dim.sixteen_le_volume S κ
  show 4 ≤ Dim.modBits S κ
  unfold Dim.modBits; omega

theorem envOK_G (S κ k : ℕ) : EnvOK (D := dims S κ) (bindVar (envG S κ) "i" k) (dims S κ).mb
    (2 ^ (dims S κ).b) (envG S κ "NW") :=
  EnvOK.bind (x := "i") ⟨envD_K S κ, envD_N S κ, envD_mb S κ, envD_W S κ, rfl⟩ (by decide) k

theorem trapBC (S κ : ℕ) : envG S κ "BC" = (dims S κ).mb + (dims S κ).K := by
  rw [env_BC, envD_mb, envD_K]
theorem trapTn (S κ : ℕ) : envG S κ "Tn" = (dims S κ).mb * (dims S κ).K := by
  rw [env_Tn, envD_mb, envD_K]

theorem bufsOK_explut (S : ℕ) : BufsOK (explutCircuit S) where
  sB := rfl
  zk := rfl
  tr := rfl
  it := by unfold NoBufVar; rw [buffers_explutCircuit]; decide
  zi := by unfold NoBufVar; rw [buffers_explutCircuit]; decide
  r := by unfold NoBufVar; rw [buffers_explutCircuit]; decide
  h := by unfold NoBufVar; rw [buffers_explutCircuit]; decide
  ci := by unfold NoBufVar; rw [buffers_explutCircuit]; decide
  cj := by unfold NoBufVar; rw [buffers_explutCircuit]; decide

/-! ### `safe_keyMid` with the word-level term -/

/-- The safety of the term at the sizes of the circuit, in the form `sf_safe` leaves it. -/
theorem safe_trapTermW_G {S κ : ℕ} {E : String → ℕ} (h1 : E "K" = envG S κ "K")
    (h2 : E "N" = envG S κ "N") (h3 : E "mb" = envG S κ "mb") (h4 : E "W" = envG S κ "W")
    (h5 : E "NW" = envG S κ "NW") (h6 : E "BC" = envG S κ "BC") (h7 : E "Tn" = envG S κ "Tn")
    (h8 : E "i" < envG S κ "W") (h9 : E "j" < envG S κ "mb") (h10 : E "k" < envG S κ "K") :
    Safe (explutCircuit S) κ trapTermW E :=
  safe_trapTermW (explutCircuit S) κ (bufsOK_explut S)
    (D := dims S κ) (M := (dims S κ).mb) (W := 2 ^ (dims S κ).b) (V := envG S κ "NW")
    ⟨h1.trans (envD_K S κ), h2.trans (envD_N S κ), h3.trans (envD_mb S κ),
      h4.trans (envD_W S κ), h5⟩ (envE_NW S κ) (four_le_K S κ)
    (h6.trans (trapBC S κ)) (h7.trans (trapTn S κ)) rfl rfl rfl (envD_W S κ ▸ h8) (envD_mb S κ ▸ h9)
    (envD_K S κ ▸ h10)

/-- `safe_trapTermW_G` for the term abstracted by `generalize` (so that `simp [Safe]` cannot
unfold it). -/
theorem safe_trapTermW_T {S κ : ℕ} {T : Node} {E : String → ℕ} (hT : trapTermW = T)
    (h1 : E "K" = envG S κ "K")
    (h2 : E "N" = envG S κ "N") (h3 : E "mb" = envG S κ "mb") (h4 : E "W" = envG S κ "W")
    (h5 : E "NW" = envG S κ "NW") (h6 : E "BC" = envG S κ "BC") (h7 : E "Tn" = envG S κ "Tn")
    (h8 : E "i" < envG S κ "W") (h9 : E "j" < envG S κ "mb") (h10 : E "k" < envG S κ "K") :
    Safe (explutCircuit S) κ T E :=
  hT ▸ safe_trapTermW_G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- `sf_safe`, where a word-level trapdoor term (left folded) is closed by `safe_trapTerm_G`. -/
macro "sf_safe_trap" : tactic => `(tactic| (
  simp only [ctRows, dotRow, pkRows, pkCell, tensorRows, tensorRow, SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, outShape_RAdd, outShape_RSub, outShape_MatMulT, outShape_VecMat, outShape_Aut, outShape_GInvT, outShape_GDec, outShape_ScaleG, outShape_MonoMul, outShape_EncBit, outShape_LutCoefs, outShape_Decode, outShape_InBox, outShape_Mask, outShape_SampleBox, outShape_Pack, outShape_Unpack, outShape_Frame, outShape_Const, outShape_RotBlocks, outShape_Field, outShape_TableParse, true_and, and_true,
    safe_digitRows_Acur, safe_digitRows_Cm, safe_digitRows_Ak, safe_digitRows_Mid,
    safe_digitRows_Gc, safe_digitRows_aG, noBufVar_row, noBufVar_col, noBufVar_i, noBufVar_j, noBufVar_k, noBufVar_t]
  simp (config := {decide := true}) only [RAdd, RSub, MatMulT, VecMat, Aut, GInvT, GDec, ScaleG, MonoMul, EncBit, LutCoefs, Decode, InBox, Mask, SampleBox, Pack, Unpack, Frame, Const, RotBlocks, Field, TableParse,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    bufsf_sin, bufsf_sout, bufsf_ein, bufsf_eout, bufsf_kin, bufsf_kout, bufsf_din, bufsf_dout, bufsf_xlen, bufsf_klen, bufsf_dlen, bufsf_klo, bufsf_flen, bufsf_fok, bufsf_tok, bufsf_vok, bufsf_bok, bufsf_zbit, bufsf_mu, bufsf_wM, bufsf_wS, bufsf_wC, bufsf_wT, bufsf_wX, bufsf_wU, bufsf_xb, bufsf_tab, bufsf_mode, bufsf_mpk, bufsf_tr, bufsf_ct, bufsf_key, bufsf_one, bufsf_r1, bufsf_acc, bufsf_e10, bufsf_e01, bufsf_sv, bufsf_sw, bufsf_g0, bufsf_g1, bufsf_x1, bufsf_x2, bufsf_x3, bufsf_g2, bufsf_ck, bufsf_ccur, bufsf_Acur, bufsf_Ak, bufsf_Mid, bufsf_Gc, bufsf_Cm, bufsf_aG, bufsf_tA, bufsf_zero, bufsf_VA, bufsf_VM, bufsf_VC, bufsf_VG, bufsf_big, bufsf_big2, bufsf_Ar, bufsf_cr, bufsf_coef, bufsf_yk, bufsf_gk, bufsf_tg, bufsf_zk, bufsf_sB, bufsf_sT, Component.env, lookup_cons_ite, pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  repeat' (first | apply And.intro | intro _ _)
  all_goals first
    | (apply AdvancedCryptography.ExpLUT.Arch.KGC2.Words.safe_trapTermW_T <;>
        first | assumption |
          (simp (config := {decide := true}) only [ite_true, ite_false, bindVar] <;> assumption))
    | (with_reducible exact tensor_scratch_bound _ _)
    | (rename_i r hr j hj c hc
       first
         | (with_reducible refine tensor_cell_bound hc hr ?_)
         | (with_reducible refine tensor_cell_bound hj hr ?_)
         | (with_reducible refine pk_plain_bound hc hj ?_)
         | (with_reducible refine pk_plain_bound hj hr ?_)
       clear hc hj hr c j r
       sf_arith)
    | (rename_i r hr c hc; (with_reducible refine pk_plain_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; (with_reducible refine tensor_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; with_reducible exact ct_row_bound hr)
    | (rename_i r hr c hc; (with_reducible refine ct_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | sf_arith))

end AdvancedCryptography.ExpLUT.Arch.KGC2.Words
