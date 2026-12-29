import PE.ExpLUT.RunKeyGenBuf
import PE.ExpLUT.RunKeyGenTrapSafe

/-!
# Runs of the word-level nodes of the trapdoor shift

`zip_run` (one word loop), `round_run`/`autR_run` (`σ_g` by scatter and fold), `grid_run`
(the short schoolbook product), on rings stored word by word in `sB`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.KGC2.Words

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch Finset
open AdvancedCryptography.ExpLUT.Arch.EncRun

variable {D : Dims}

section Word
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

theorem read_one {s : Store} {env : String → ℕ} {r : Ref} {L p : ℕ} {f : ℕ → Rg D}
    (h : HasR D.N D.K s r.buf L f) (hi : r.idx.eval κ env = p) (hp : p < L * D.N) :
    rdRef κ s env r 1 = Schoolbook.word D (Schoolbook.flat D f p) := by
  unfold rdRef; rw [h, hi]; simp only [Option.getD_some, List.toList_toArray]
  exact Schoolbook.read_word f hp

include hc in
/-- **One word operation** between buffers of ring elements. -/
theorem wcall (o : Short.Op) {imp : Impl (Short.component o)} {r0 r1 ro : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call ⟨Short.component o, imp⟩ ["K"] [r0, r1] [ro]) env)
    (hs : Fits impl κ env s) (hK : env "K" = D.K)
    {L0 L1 Lo p0 p1 po : ℕ} {f0 f1 fo : ℕ → Rg D}
    (h0 : HasR D.N D.K s r0.buf L0 f0) (e0 : r0.idx.eval κ env = p0) (hp0 : p0 < L0 * D.N)
    (h1 : HasR D.N D.K s r1.buf L1 f1) (e1 : r1.idx.eval κ env = p1) (hp1 : p1 < L1 * D.N)
    (ho : HasR D.N D.K s ro.buf Lo fo) (eo : ro.idx.eval κ env = po) (hpo : po < Lo * D.N)
    {z : ZMod D.q}
    (hz : ∀ cs, (Short.component o).meaning [D.K] [Schoolbook.word D (Schoolbook.flat D f0 p0),
      Schoolbook.word D (Schoolbook.flat D f1 p1)] cs = [Schoolbook.word D z]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ ro.buf → s'.lookup c = s.lookup c) ∧
      HasR D.N D.K s' ro.buf Lo (Schoolbook.pack D (Function.update (Schoolbook.flat D fo) po z)))
      (Node.run impl κ H (.call ⟨Short.component o, imp⟩ ["K"] [r0, r1] [ro]) env s) := by
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := Schoolbook.word D z)
    fun cs => ?_)
  · rintro s' ⟨hs', hk, hw⟩
    refine ⟨hs', hk, ?_⟩
    unfold HasR
    rw [hw _ ho, eo, Schoolbook.write_word fo hpo]
  · show (Short.component o).meaning [env "K"] [rdRef κ s env r0 1, rdRef κ s env r1 1] cs = _
    rw [hK, read_one κ h0 e0 hp0, read_one κ h1 e1 hp1]
    exact hz cs



/-- The words after the first `c` operations of `zipW`. -/
def zipF (F : ZMod D.q → ZMod D.q → ZMod D.q) (u : ℕ → ZMod D.q) (p0 p1 po c : ℕ) :
    ℕ → ZMod D.q :=
  fun p => if po ≤ p ∧ p < po + c then F (u (p0 + (p - po))) (u (p1 + (p - po))) else u p

theorem zipF_zero (F : ZMod D.q → ZMod D.q → ZMod D.q) (u : ℕ → ZMod D.q) (p0 p1 po : ℕ) :
    zipF F u p0 p1 po 0 = u := by
  funext p; simp [zipF]

theorem zipF_succ (F : ZMod D.q → ZMod D.q → ZMod D.q) (u : ℕ → ZMod D.q) {p0 p1 po c : ℕ}
    (hd : ∀ z' < c, po + z' ≠ p0 + c ∧ po + z' ≠ p1 + c) :
    Function.update (zipF F u p0 p1 po c) (po + c)
      (F (zipF F u p0 p1 po c (p0 + c)) (zipF F u p0 p1 po c (p1 + c))) =
      zipF F u p0 p1 po (c + 1) := by
  have e0 : zipF F u p0 p1 po c (p0 + c) = u (p0 + c) := by
    unfold zipF; rw [if_neg]; rintro ⟨h1, h2⟩
    exact (hd (p0 + c - po) (by omega)).1 (by omega)
  have e1 : zipF F u p0 p1 po c (p1 + c) = u (p1 + c) := by
    unfold zipF; rw [if_neg]; rintro ⟨h1, h2⟩
    exact (hd (p1 + c - po) (by omega)).2 (by omega)
  rw [e0, e1]
  funext p
  by_cases hp : p = po + c
  · subst hp; simp [zipF]
  · rw [Function.update_of_ne hp]
    unfold zipF
    by_cases h : po ≤ p ∧ p < po + c
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by omega)]

theorem zipF_in (F : ZMod D.q → ZMod D.q → ZMod D.q) (u : ℕ → ZMod D.q) (p0 p1 po c i : ℕ)
    (hi : i < c) : zipF F u p0 p1 po c (po + i) = F (u (p0 + i)) (u (p1 + i)) := by
  unfold zipF; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem zipF_out (F : ZMod D.q → ZMod D.q → ZMod D.q) (u : ℕ → ZMod D.q) {p0 p1 po c p : ℕ}
    (hp : p < po ∨ po + c ≤ p) : zipF F u p0 p1 po c p = u p := by
  unfold zipF; rw [if_neg (by omega)]

include hc in
/-- **A loop of word operations** in one buffer. Reads never see an earlier write of the loop. -/
theorem zip_run (o : Short.Op) {imp : Impl (Short.component o)} (F : ZMod D.q → ZMod D.q → ZMod D.q)
    (hF : ∀ x y cs, (Short.component o).meaning [D.K] [Schoolbook.word D x, Schoolbook.word D y] cs =
      [Schoolbook.word D (F x y)])
    {b : String} {i0 i1 io : Index} {n : Size} {env : String → ℕ} {s : Store} {L : ℕ}
    {f : ℕ → Rg D} {p0 p1 po c : ℕ}
    (hsafe : Safe impl κ (zipW o imp b i0 i1 io n) env) (hs : Fits impl κ env s)
    (hK : env "K" = D.K) (hb : HasR D.N D.K s b L f)
    (e0 : ∀ z, i0.eval κ (bindVar env "zi" z) = p0) (e1 : ∀ z, i1.eval κ (bindVar env "zi" z) = p1)
    (eo : ∀ z, io.eval κ (bindVar env "zi" z) = po) (hn : n.eval κ env = c)
    (hr0 : p0 + c ≤ L * D.N) (hr1 : p1 + c ≤ L * D.N) (hro : po + c ≤ L * D.N)
    (hd : ∀ z' z, z' < z → z < c → po + z' ≠ p0 + z ∧ po + z' ≠ p1 + z) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ b → s'.lookup x = s.lookup x) ∧
      HasR D.N D.K s' b L (Schoolbook.pack D (zipF F (Schoolbook.flat D f) p0 p1 po c)))
      (Node.run impl κ H (zipW o imp b i0 i1 io n) env s) := by
  obtain ⟨hv, hbody⟩ := hsafe
  have I0 : (fun c' t => Fits impl κ env t ∧ (∀ x, x ≠ b → t.lookup x = s.lookup x) ∧
      HasR D.N D.K t b L (Schoolbook.pack D (zipF F (Schoolbook.flat D f) p0 p1 po c'))) 0 s := by
    refine ⟨hs, fun _ _ => rfl, ?_⟩
    rw [zipF_zero, Schoolbook.pack_flat]; exact hb
  have h := good_loop impl κ H NF (i := "zi") (n := n) (b := .call ⟨Short.component o, imp⟩ ["K"]
      [⟨b, plusZ i0⟩, ⟨b, plusZ i1⟩] [⟨b, plusZ io⟩]) (env := env) (s := s)
    (fun c' t => Fits impl κ env t ∧ (∀ x, x ≠ b → t.lookup x = s.lookup x) ∧
      HasR D.N D.K t b L (Schoolbook.pack D (zipF F (Schoolbook.flat D f) p0 p1 po c')))
    (fun z hz t ⟨ht, hl, hB⟩ => ?_) I0
  · rw [hn] at h; exact h
  rw [hn] at hz
  have ez : bindVar env "zi" z "zi" = z := by simp [bindVar]
  have hKz : bindVar env "zi" z "K" = D.K := by simp [bindVar, hK]
  refine good_mono NF ?_ (wcall impl κ H NF hc o (hbody z (hn ▸ hz))
    ((fits_bindVar impl κ z hv t).mpr ht) hKz hB
    (by rw [eval_plusZ, e0, ez]) (by omega) hB (by rw [eval_plusZ, e1, ez]) (by omega)
    hB (by rw [eval_plusZ, eo, ez]) (by omega) (fun cs => hF _ _ cs))
  rintro t' ⟨ht', hl', hB'⟩
  refine ⟨(fits_bindVar impl κ z hv t').mp ht', fun x hx => (hl' x hx).trans (hl x hx), ?_⟩
  rw [Schoolbook.flat_pack, zipF_succ F _ (fun z' hz' => hd z' z hz' hz)] at hB'
  exact hB'

end Word

/-! ### Rings of words -/

theorem pack_ring (u : ℕ → ZMod D.q) (x : Rg D) (r : ℕ)
    (h : ∀ i < D.N, u (r * D.N + i) = Schoolbook.coeff x i) : Schoolbook.pack D u r = x := by
  apply Negacyclic.ext
  funext i
  rw [Schoolbook.pack, Negacyclic.coeffs_ofCoeffs, h i i.isLt]
  simp [Schoolbook.coeff, i.isLt]

theorem flat_ring (f : ℕ → Rg D) {r i : ℕ} (hi : i < D.N) :
    Schoolbook.flat D f (r * D.N + i) = Schoolbook.coeff (f r) i := Schoolbook.flat_at f r hi

/-- The rings of `pack D u` outside `[M, M + 4)` are those of `f` when the words are. -/
theorem pack_frame (u : ℕ → ZMod D.q) (f : ℕ → Rg D) (M : ℕ)
    (h : ∀ p, (p < M * D.N ∨ (M + 4) * D.N ≤ p) → u p = Schoolbook.flat D f p) :
    ∀ r, (r < M ∨ M + 4 ≤ r) → Schoolbook.pack D u r = f r := by
  intro r hr
  refine pack_ring u (f r) r fun i hi => ?_
  rw [h, flat_ring f hi]
  rcases hr with hr | hr
  · left
    have := Nat.mul_le_mul_right D.N (show r + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right D.N hr
    omega

section Runs
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

theorem minus_mean (x y : ZMod D.q) (cs : List Bool) :
    (Short.component .minus).meaning [D.K] [Schoolbook.word D x, Schoolbook.word D y] cs =
      [Schoolbook.word D (x - y)] := Schoolbook.scalar_sub x y cs

theorem plus_mean (x y : ZMod D.q) (cs : List Bool) :
    (Short.component .plus).meaning [D.K] [Schoolbook.word D x, Schoolbook.word D y] cs =
      [Schoolbook.word D (x + y)] := Schoolbook.scalar_add x y cs



include hc in
theorem clear3_run {env : String → ℕ} {s : Store} {M W V L : ℕ} {f : ℕ → Rg D}
    (he : EnvOK (D := D) env M W V) (hL : M + 4 ≤ L)
    (hsafe : Safe impl κ clear3 env) (hs : Fits impl κ env s)
    (hB : HasR D.N D.K s "sB" L f) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ x, x ≠ "sB" → t.lookup x = s.lookup x) ∧
      HasR D.N D.K t "sB" L (Schoolbook.pack D (fun p =>
        if M * D.N ≤ p ∧ p < M * D.N + 3 * D.N then 0 else Schoolbook.flat D f p)))
      (Node.run impl κ H clear3 env s) := by
  have hLN := Nat.mul_le_mul_right D.N hL
  have e : ∀ z, iM.eval κ (bindVar env "zi" z) = M * D.N := fun z => by
    simp [iM, Index.eval, Size.eval, bindVar, he.mb, he.N]
  refine good_mono NF ?_ (zip_run impl κ H NF hc .minus (fun x y => x - y) minus_mean hsafe hs he.K
    hB e e e (c := 3 * D.N) (by simp [Size.eval, he.N]) (by rw [Nat.add_mul] at hLN; omega)
    (by rw [Nat.add_mul] at hLN; omega) (by rw [Nat.add_mul] at hLN; omega) (fun _ _ h _ => by omega))
  rintro t ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  convert h3 using 3
  simp only [zipF, sub_self]

/-- The scratch words after `r` outer and `h` inner rounds of the scatter. -/
def scF (x : Rg D) (W V M : ℕ) (u : ℕ → ZMod D.q) (r h : ℕ) : ℕ → ZMod D.q :=
  fun p => if M * D.N ≤ p ∧ p < M * D.N + 3 * D.N then AutScatter.part x W V r h (p - M * D.N)
    else u p

theorem scF_step (x : Rg D) {W V M h r : ℕ} (u : ℕ → ZMod D.q) (hNM : V * W = D.N) (hh : h < V)
    (hr : r < W) (hx : u ((M + 3) * D.N + (h * W + r)) = Schoolbook.coeff x (h * W + r)) :
    Function.update (scF x W V M u r h) (M * D.N + AutScatter.pos W V h r)
      (scF x W V M u r h (M * D.N + AutScatter.pos W V h r) +
        scF x W V M u r h ((M + 3) * D.N + (h * W + r))) = scF x W V M u r (h + 1) := by
  obtain ⟨h1, h2⟩ := AutScatter.pos_lt (D := D) hNM hh hr
  have ex : scF x W V M u r h ((M + 3) * D.N + (h * W + r)) = Schoolbook.coeff x (h * W + r) := by
    unfold scF; rw [if_neg (by rw [Nat.add_mul] at *; omega)]; exact hx
  rw [ex]
  funext p
  by_cases hp : p = M * D.N + AutScatter.pos W V h r
  · subst hp
    simp only [Function.update_self, scF, Nat.add_sub_cancel_left]
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, AutScatter.part_step]
    simp [AutScatter.term]
  · rw [Function.update_of_ne hp]
    unfold scF
    split_ifs with hq
    · rw [AutScatter.part_step]
      simp only [AutScatter.term]
      rw [if_neg (by omega), add_zero]
    · rfl

include hc in
theorem scat_run {env : String → ℕ} {s : Store} {M W V L : ℕ} {u : ℕ → ZMod D.q} {x : Rg D}
    (he : EnvOK (D := D) env M W V) (hNM : V * W = D.N) (hL : M + 4 ≤ L)
    (hsafe : Safe impl κ scatW env) (hs : Fits impl κ env s)
    (hB : HasR D.N D.K s "sB" L (Schoolbook.pack D u))
    (hz : ∀ p < 3 * D.N, u (M * D.N + p) = 0)
    (hx : ∀ i < D.N, u ((M + 3) * D.N + i) = Schoolbook.coeff x i) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ y, y ≠ "sB" → t.lookup y = s.lookup y) ∧
      HasR D.N D.K t "sB" L (Schoolbook.pack D (scF x W V M u W 0)))
      (Node.run impl κ H scatW env s) := by
  have hLN := Nat.mul_le_mul_right D.N hL
  rw [Nat.add_mul] at hLN
  obtain ⟨hvr, hsr⟩ := hsafe
  have I0 : scF x W V M u 0 0 = u := by
    funext p; unfold scF
    split_ifs with h
    · rw [AutScatter.part_zero, ← hz (p - M * D.N) (by omega), Nat.add_sub_cancel' h.1]
    · rfl
  have hW : (Size.var "W").eval κ env = W := he.W
  have h := good_loop impl κ H NF (i := "r") (n := "W") (b := .loop "h" "NW" scCell) (env := env) (s := s)
    (fun r' t => Fits impl κ env t ∧ (∀ y, y ≠ "sB" → t.lookup y = s.lookup y) ∧
      HasR D.N D.K t "sB" L (Schoolbook.pack D (scF x W V M u r' 0)))
    (fun r' hr' t ⟨ht, hl, hBt⟩ => ?_) ⟨hs, fun _ _ => rfl, by rw [I0]; exact hB⟩
  · rw [hW] at h; exact h
  rw [hW] at hr'
  obtain ⟨hvh, hsh⟩ := hsr r' (hW ▸ hr')
  have he1 := he.bind (x := "r") (by decide) r'
  have hV : (Size.var "NW").eval κ (bindVar env "r" r') = V := he1.NW
  have h2 := good_loop impl κ H NF (i := "h") (n := "NW") (b := scCell) (env := bindVar env "r" r') (s := t)
    (fun h' t' => Fits impl κ env t' ∧ (∀ y, y ≠ "sB" → t'.lookup y = s.lookup y) ∧
      HasR D.N D.K t' "sB" L (Schoolbook.pack D (scF x W V M u r' h')))
    (fun h' hh' t' ⟨ht', hl', hBt'⟩ => ?_) ⟨ht, hl, hBt⟩
  · rw [hV] at h2
    refine good_mono NF ?_ h2
    rintro t2 ⟨a1, a2, a3⟩
    refine ⟨a1, a2, ?_⟩
    have hn : scF x W V M u r' V = scF x W V M u (r' + 1) 0 := by
      funext p; unfold scF; rw [AutScatter.part_next]
    rw [← hn]; exact a3
  rw [hV] at hh'
  have he2 := he1.bind (x := "h") (by decide) h'
  obtain ⟨hpl, hpo⟩ := AutScatter.pos_lt (D := D) hNM hh' hr'
  have es : sIdx.eval κ (bindVar (bindVar env "r" r') "h" h') = M * D.N + AutScatter.pos W V h' r' := by
    simp only [sIdx]; w_idx; rw [he.mb, he.N, he.W, he.NW]; unfold AutScatter.pos; ring
  have ea : aIdx.eval κ (bindVar (bindVar env "r" r') "h" h') = (M + 3) * D.N + (h' * W + r') := by
    simp only [aIdx]; w_idx; rw [he.mb, he.N, he.W]; ring
  have hf2 : Fits impl κ (bindVar (bindVar env "r" r') "h" h') t' :=
    (fits_bindVar impl κ h' hvh t').mpr ((fits_bindVar impl κ r' hvr t').mpr ht')
  refine good_mono NF ?_ (wcall impl κ H NF hc .plus (hsh h' (hV ▸ hh')) hf2 he2.K
    hBt' es (by omega) hBt' ea (by rw [Nat.add_mul] at *; omega) hBt' es (by omega)
    (fun cs => plus_mean _ _ cs))
  rintro t3 ⟨a1, a2, a3⟩
  refine ⟨(fits_bindVar impl κ r' hvr t3).mp ((fits_bindVar impl κ h' hvh t3).mp a1),
    fun y hy => (a2 y hy).trans (hl' y hy), ?_⟩
  rw [Schoolbook.flat_pack, scF_step x u hNM hh' hr' (hx _ hpl)] at a3
  exact a3

/-- The ring `M + 3` and the rings outside `[M, M + 4)` after some steps. -/
def RingsOK (L M : ℕ) (f : ℕ → Rg D) (y : Rg D) (t : Store) : Prop :=
  ∃ g, HasR D.N D.K t "sB" L g ∧ g (M + 3) = y ∧ ∀ r, (r < M ∨ M + 4 ≤ r) → g r = f r

include hc in
theorem round_run {env : String → ℕ} {s : Store} {M W V L : ℕ} {f : ℕ → Rg D}
    (he : EnvOK (D := D) env M W V) (hNM : V * W = D.N) (hL : M + 4 ≤ L)
    (hsafe : Safe impl κ roundW env) (hs : Fits impl κ env s)
    (hB : HasR D.N D.K s "sB" L f) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ y, y ≠ "sB" → t.lookup y = s.lookup y) ∧
      RingsOK L M f (aut D.N (1 + 2 * V) (f (M + 3))) t)
      (Node.run impl κ H roundW env s) := by
  have hLN := Nat.mul_le_mul_right D.N hL
  rw [Nat.add_mul] at hLN
  obtain ⟨s1, s2, s3, s4, -⟩ := hsafe
  rw [roundW, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (clear3_run impl κ H NF hc he hL s1 hs hB) fun t1 ⟨a1, a2, a3⟩ => ?_
  let x := f (M + 3)
  refine good_bind NF (scat_run impl κ H NF hc (x := x) he hNM hL s2 a1 a3
    (fun p hp => by beta_reduce; rw [if_pos ⟨by omega, by omega⟩])
    (fun i hi => by
      beta_reduce; rw [if_neg (by rw [Nat.add_mul]; omega), flat_ring f hi]))
    fun t2 ⟨b1, b2, b3⟩ => ?_
  have eM : ∀ z, iM.eval κ (bindVar env "zi" z) = M * D.N := fun z => by
    simp [iM, Index.eval, Size.eval, bindVar, he.mb, he.N]
  have eM1 : ∀ z, iM1.eval κ (bindVar env "zi" z) = (M + 1) * D.N := fun z => by
    simp [iM1, Index.eval, Size.eval, bindVar, he.mb, he.N]
  have eM2 : ∀ z, iM2.eval κ (bindVar env "zi" z) = (M + 2) * D.N := fun z => by
    simp [iM2, Index.eval, Size.eval, bindVar, he.mb, he.N]
  have eM3 : ∀ z, iM3.eval κ (bindVar env "zi" z) = (M + 3) * D.N := fun z => by
    simp [iM3, Index.eval, Size.eval, bindVar, he.mb, he.N]
  have eN : (Size.var "N").eval κ env = D.N := he.N
  refine good_bind NF (zip_run impl κ H NF hc .minus (fun x y => x - y) minus_mean s3 b1 he.K b3
    eM eM1 eM eN (by omega) (by rw [Nat.add_mul]; omega) (by omega)
    (fun z' z h1 h2 => ⟨by omega, by rw [Nat.add_mul]; omega⟩)) fun t3 ⟨c1, c2, c3⟩ => ?_
  refine good_mono NF ?_ (zip_run impl κ H NF hc .plus (fun x y => x + y) plus_mean s4 c1 he.K c3
    eM eM2 eM3 eN (by omega) (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    (fun z' z h1 h2 => ⟨by rw [Nat.add_mul]; omega, by rw [Nat.add_mul, Nat.add_mul]; omega⟩))
  rintro t4 ⟨d1, d2, d3⟩
  rw [Schoolbook.flat_pack] at d3
  rw [Schoolbook.flat_pack] at d3
  set u1 : ℕ → ZMod D.q := fun p => if M * D.N ≤ p ∧ p < M * D.N + 3 * D.N then 0
    else Schoolbook.flat D f p with hu1
  set u2 := scF x W V M u1 W 0 with hu2
  set u3 := zipF (fun x y => x - y) u2 (M * D.N) ((M + 1) * D.N) (M * D.N) D.N with hu3
  have k2 : ∀ q < 3 * D.N, u2 (M * D.N + q) = AutScatter.scat x W V q := fun q hq => by
    rw [hu2, scF, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, AutScatter.part_last]
  have k2o : ∀ p, (p < M * D.N ∨ M * D.N + 3 * D.N ≤ p) → u2 p = Schoolbook.flat D f p := by
    intro p hp
    rw [hu2, scF, if_neg (by omega), hu1]; beta_reduce; rw [if_neg (by omega)]
  refine ⟨d1, fun y hy => (d2 y hy).trans ((c2 y hy).trans ((b2 y hy).trans (a2 y hy))), _, d3,
    ?_, ?_⟩
  · rw [← AutScatter.fold_scat x hNM]
    refine pack_ring _ _ _ fun i hi => ?_
    rw [zipF_in _ _ _ _ _ _ _ hi, hu3, zipF_in _ _ _ _ _ _ _ hi,
      zipF_out _ _ (Or.inr (by lin)),
      k2 _ (by omega), show (M + 1) * D.N + i = M * D.N + (D.N + i) by ring,
      k2 _ (by omega), show (M + 2) * D.N + i = M * D.N + (2 * D.N + i) by ring, k2 _ (by omega)]
    simp only [Schoolbook.coeff, hi, dite_true, Negacyclic.coeffs_add, Negacyclic.coeffs_sub,
      Pi.add_apply, Pi.sub_apply, Schoolbook.pack, Negacyclic.coeffs_ofCoeffs]
    simp
  · refine pack_frame _ f M fun p hp => ?_
    rw [zipF_out _ _ (by lin), hu3, zipF_out _ _ (by lin), k2o _ (by lin)]

include hc in
/-- **`σ_{g^i}` of ring `M + 3`** by `i` rounds. -/
theorem autR_run {env : String → ℕ} {s : Store} {M W V L i : ℕ} {f : ℕ → Rg D}
    (he : EnvOK (D := D) env M W V) (hNM : V * W = D.N) (hL : M + 4 ≤ L) (hi : env "i" = i)
    (hsafe : Safe impl κ (.loop "it" "i" roundW) env) (hs : Fits impl κ env s)
    (hB : HasR D.N D.K s "sB" L f) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ y, y ≠ "sB" → t.lookup y = s.lookup y) ∧
      RingsOK L M f (aut D.N ((1 + 2 * V) ^ i) (f (M + 3))) t)
      (Node.run impl κ H (.loop "it" "i" roundW) env s) := by
  obtain ⟨hv, hb⟩ := hsafe
  have hI : (Size.var "i").eval κ env = i := hi
  have h := good_loop impl κ H NF (i := "it") (n := "i") (b := roundW) (env := env) (s := s)
    (fun c t => Fits impl κ env t ∧ (∀ y, y ≠ "sB" → t.lookup y = s.lookup y) ∧
      RingsOK L M f (aut D.N ((1 + 2 * V) ^ c) (f (M + 3))) t)
    (fun c hc' t ⟨ht, hl, g, hg, hg3, hgf⟩ => ?_)
    ⟨hs, fun _ _ => rfl, f, hB, by rw [pow_zero, aut_one], fun _ _ => rfl⟩
  · rw [hI] at h; exact h
  have he1 := he.bind (x := "it") (by decide) c
  refine good_mono NF ?_ (round_run impl κ H NF hc he1 hNM hL (hb c hc')
    ((fits_bindVar impl κ c hv t).mpr ht) hg)
  rintro t' ⟨a1, a2, g', a3, a4, a5⟩
  refine ⟨(fits_bindVar impl κ c hv t').mp a1, fun y hy => (a2 y hy).trans (hl y hy), g', a3, ?_,
    fun r hr => (a5 r hr).trans (hgf r hr)⟩
  rw [a4, hg3, aut_aut (AutScatter.odd_g V), ← pow_succ']

theorem times_mean (x y : ZMod D.q) (hx : zabs x ≤ 16) (cs : List Bool) :
    (Short.component .times).meaning [D.K] [Schoolbook.word D x, Schoolbook.word D y] cs =
      [Schoolbook.word D (x * y)] := Schoolbook.scalar_mul x y hx cs

/-- The grid invariant: the two product rings hold `A`, the words outside them and the product
slot are those of `u`. -/
def GridInv (L M : ℕ) (u : ℕ → ZMod D.q) (A : ℕ → ZMod D.q) (t : Store) : Prop :=
  ∃ u', HasR D.N D.K t "sB" L (Schoolbook.pack D u') ∧
    (∀ p < 2 * D.N, u' (M * D.N + p) = A p) ∧
    ∀ p, (p < M * D.N ∨ M * D.N + 2 * D.N < p) → u' p = u p

include hc in
theorem gCell_run {env : String → ℕ} {s s₀ : Store} {M W V L LZ i k ci cj : ℕ}
    {u A : ℕ → ZMod D.q} {zf : ℕ → Rg D} {x y : Rg D}
    (he : EnvOK (D := D) env M W V) (hL : M + 4 ≤ L) (hi : env "i" = i) (hk : env "k" = k)
    (hci : env "ci" = ci) (hcj : env "cj" = cj) (hci' : ci < D.N) (hcj' : cj < D.N)
    (hzl : i * D.K + k < LZ) (hzk : HasR D.N D.K s "zk" LZ zf) (hx : zf (i * D.K + k) = x)
    (hxs : cnorm x ≤ 16) (hy : ∀ c < D.N, u ((M + 3) * D.N + c) = Schoolbook.coeff y c)
    (hsafe : Safe impl κ gCell env) (hs : Fits impl κ env s)
    (hfr : ∀ b, b ≠ "sB" → s.lookup b = s₀.lookup b)
    (hG : GridInv L M u A s) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ "sB" → t.lookup b = s₀.lookup b) ∧
      GridInv L M u (fun p => A p + if ci + cj = p then Schoolbook.coeff x ci * Schoolbook.coeff y cj
        else 0) t)
      (Node.run impl κ H gCell env s) := by
  obtain ⟨u', hB, hA, hU⟩ := hG
  have hLN := Nat.mul_le_mul_right D.N hL
  rw [Nat.add_mul] at hLN
  obtain ⟨s1, s2, -⟩ := hsafe
  rw [gCell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have ez : zIdx.eval κ env = (i * D.K + k) * D.N + ci := by
    simp only [zIdx]; w_idx; rw [he.K, he.N, hi, hk, hci]; ring
  have ey : yIdx.eval κ env = (M + 3) * D.N + cj := by
    simp only [yIdx]; w_idx; rw [he.mb, he.N, hcj]
  have e2 : iM2.eval κ env = (M + 2) * D.N := by
    simp only [iM2]; w_idx; rw [he.mb, he.N]
  have ec : cIdx.eval κ env = M * D.N + (ci + cj) := by
    simp only [cIdx]; w_idx; rw [he.mb, he.N, hci, hcj]
  have hzb : (i * D.K + k) * D.N + ci < LZ * D.N := by
    have := Nat.mul_le_mul_right D.N (show i * D.K + k + 1 ≤ LZ by omega)
    rw [Nat.succ_mul] at this; omega
  have hxs' : zabs (Schoolbook.coeff x ci) ≤ 16 := by
    rw [Schoolbook.coeff, dite_eq_left hci']
    exact (zabs_coeffs_le_cnorm _ _).trans hxs
  have rz : Schoolbook.flat D zf ((i * D.K + k) * D.N + ci) = Schoolbook.coeff x ci := by
    rw [flat_ring zf hci', hx]
  have ry : Schoolbook.flat D (Schoolbook.pack D u') ((M + 3) * D.N + cj) = Schoolbook.coeff y cj := by
    rw [Schoolbook.flat_pack, hU _ (Or.inr (by lin)), hy cj hcj']
  refine good_bind NF (wcall impl κ H NF hc .times s1 hs he.K hzk ez hzb hB ey (by lin) hB e2
    (by lin) (fun cs => times_mean _ _ (rz ▸ hxs') cs)) fun t1 ⟨a1, a2, a3⟩ => ?_
  have ry' : u' ((M + 3) * D.N + cj) = Schoolbook.coeff y cj := by
    rw [hU _ (Or.inr (by lin)), hy cj hcj']
  simp only [Schoolbook.flat_pack, rz, ry'] at a3
  let z := Schoolbook.coeff x ci * Schoolbook.coeff y cj
  refine good_mono NF ?_ (wcall impl κ H NF hc .plus s2 a1 he.K a3 ec (by lin) a3 e2 (by lin)
    a3 ec (by lin) (fun cs => plus_mean _ _ cs))
  rintro t2 ⟨b1, b2, b3⟩
  refine ⟨b1, fun b hb => (b2 b hb).trans ((a2 b hb).trans (hfr b hb)), _, b3, ?_, ?_⟩
  · intro p hp
    try simp only [Schoolbook.flat_pack]
    by_cases he' : ci + cj = p
    · subst he'
      rw [Function.update_self, if_pos rfl, Function.update_of_ne (by lin), hA _ hp,
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by lin), hA _ hp, if_neg he',
        add_zero]
  · intro p hp
    try simp only [Schoolbook.flat_pack]
    rw [Function.update_of_ne (by lin), Function.update_of_ne (by lin), hU _ hp]

include hc in
/-- **The short schoolbook grid**: rings `M, M + 1` hold the two halves of `x y`. -/
theorem grid_run {env : String → ℕ} {s : Store} {M W V L LZ i k : ℕ}
    {u : ℕ → ZMod D.q} {zf : ℕ → Rg D} {x y : Rg D}
    (he : EnvOK (D := D) env M W V) (hL : M + 4 ≤ L) (hi : env "i" = i) (hk : env "k" = k)
    (hzl : i * D.K + k < LZ) (hzk : HasR D.N D.K s "zk" LZ zf) (hx : zf (i * D.K + k) = x)
    (hxs : cnorm x ≤ 16) (hy : ∀ c < D.N, u ((M + 3) * D.N + c) = Schoolbook.coeff y c)
    (hz0 : ∀ p < 2 * D.N, u (M * D.N + p) = 0)
    (hsafe : Safe impl κ gridW env) (hs : Fits impl κ env s)
    (hB : HasR D.N D.K s "sB" L (Schoolbook.pack D u)) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ "sB" → t.lookup b = s.lookup b) ∧
      GridInv L M u (Schoolbook.rows x y D.N) t)
      (Node.run impl κ H gridW env s) := by
  obtain ⟨hv1, hb1⟩ := hsafe
  have hN : (Size.var "N").eval κ env = D.N := he.N
  have h := good_loop impl κ H NF (i := "ci") (n := "N") (b := .loop "cj" "N" gCell) (env := env)
    (s := s) (fun c t => Fits impl κ env t ∧ (∀ b, b ≠ "sB" → t.lookup b = s.lookup b) ∧
      GridInv L M u (Schoolbook.rows x y c) t) (fun c hc' t ⟨ht, hl, hG⟩ => ?_)
    ⟨hs, fun _ _ => rfl, u, hB, fun p hp => by rw [hz0 p hp]; simp [Schoolbook.rows],
      fun _ _ => rfl⟩
  · rw [hN] at h; exact h
  rw [hN] at hc'
  obtain ⟨hv2, hb2⟩ := hb1 c (hN ▸ hc')
  have he1 := he.bind (x := "ci") (by decide) c
  have hN1 : (Size.var "N").eval κ (bindVar env "ci" c) = D.N := he1.N
  have h2 := good_loop impl κ H NF (i := "cj") (n := "N") (b := gCell) (env := bindVar env "ci" c)
    (s := t) (fun c' t' => Fits impl κ env t' ∧ (∀ b, b ≠ "sB" → t'.lookup b = s.lookup b) ∧
      GridInv L M u (fun p => Schoolbook.rows x y c p + Schoolbook.row x y c c' p) t')
    (fun c' hc2 t' ⟨ht', hl', hG'⟩ => ?_)
    ⟨ht, hl, by simpa [Schoolbook.row] using hG⟩
  · rw [hN1] at h2
    refine good_mono NF ?_ h2
    rintro t2 ⟨a1, a2, a3⟩
    refine ⟨a1, a2, ?_⟩
    have : (fun p => Schoolbook.rows x y c p + Schoolbook.row x y c D.N p) =
        Schoolbook.rows x y (c + 1) := by
      funext p; simp [Schoolbook.rows, Finset.sum_range_succ]
    rw [← this]; exact a3
  rw [hN1] at hc2
  have he2 := he1.bind (x := "cj") (by decide) c'
  have hf2 : Fits impl κ (bindVar (bindVar env "ci" c) "cj" c') t' :=
    (fits_bindVar impl κ c' hv2 t').mpr ((fits_bindVar impl κ c hv1 t').mpr ht')
  have hzk' : HasR D.N D.K t' "zk" LZ zf := by
    unfold HasR; rw [hl' "zk" (by decide)]; exact hzk
  refine good_mono NF ?_ (gCell_run impl κ H NF hc (s₀ := s) he2 hL
    (by simp [bindVar, hi]) (by simp [bindVar, hk]) (by simp [bindVar]) (by simp [bindVar])
    hc' hc2 hzl hzk' hx hxs hy (hb2 c' (hN1 ▸ hc2)) hf2 hl' hG')
  rintro t3 ⟨a1, a2, a3⟩
  refine ⟨(fits_bindVar impl κ c hv1 t3).mp ((fits_bindVar impl κ c' hv2 t3).mp a1), a2, ?_⟩
  have : (fun p => (Schoolbook.rows x y c p + Schoolbook.row x y c c' p) +
      if c + c' = p then Schoolbook.coeff x c * Schoolbook.coeff y c' else 0) =
      fun p => Schoolbook.rows x y c p + Schoolbook.row x y c (c' + 1) p := by
    funext p; simp [Schoolbook.row, Finset.sum_range_succ, add_assoc]
  rw [← this]; exact a3

theorem sigma_eq {W V : ℕ} (hNM : V * W = D.N) (i : ℕ) (a : Rg D) :
    sigmaE D.N D.K W i a = aut D.N ((1 + 2 * V) ^ i) a := by
  have hWp : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h0 | h0
    · have := D.N_pos; rw [h0, Nat.mul_zero] at hNM; omega
    · exact h0
  simp only [sigmaE, AutScatter.gGen_eq hWp hNM]

end Runs

end AdvancedCryptography.ExpLUT.Arch.KGC2.Words
