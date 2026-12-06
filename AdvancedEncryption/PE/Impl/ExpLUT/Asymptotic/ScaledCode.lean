import PE.Impl.ExpLUT.Asymptotic.ScaledLoops

/-! Transfer of a checked register-analysis trace to larger VM dimensions. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.ExpLUT.Prog.RedKeyC4

/-- The clock takes the full physical tape cap for every loop and ring operation.
For fixed instruction structure it is polynomial in that cap. -/
def codeClock (c : Code) (M : ℕ) : ℕ := match c with
  | .seq p q => codeClock p M + codeClock q M
  | .ifb _ p q => max (codeClock p M) (codeClock q M) + 1
  | .rep _ p => M*(2*M+codeClock p M+4)+2
  | .op .. => operationBound M M M M
  | .mv .. | .mvR .. | .drop .. => moveAllowance M
  | .app .. => appendAllowance M
  | _ => 2*M+5

theorem polynomial_codeClock (c : Code) {m : ℕ → ℕ} (hm : Cslib.PolynomiallyBounded m) :
    Cslib.PolynomiallyBounded (fun n => codeClock c (m n)) := by
  induction c <;> simp only [codeClock,operationBound,moveAllowance,appendAllowance] <;> fun_prop

structure Dimensions (base M N K n k : ℕ) : Prop where
  positive : 0 < base
  refWord : N*K ≤ M
  refDegree : N ≤ M
  refWidth : K ≤ M
  refPos : 1 ≤ M
  degree : n ≤ lift base N
  width : k ≤ lift base K

variable {b M N K n k : ℕ}
theorem Dimensions.word (h : Dimensions b M N K n k) : n*k ≤ lift b (N*K) :=
  (Nat.mul_le_mul h.degree h.width).trans (mul h.positive N K)
theorem Dimensions.inputs (h : Dimensions b M N K n k) {x : Fin 64 → ℕ} (ht : ∀ i, x i ≤ lift b M) :
    RingInputs (lift b M) n k (layout (lift b M) n k x) :=
  layout_inputs _ _ _ _ ht (h.word.trans (mono h.positive h.refWord))
    (h.degree.trans (mono h.positive h.refDegree)) (h.width.trans (mono h.positive h.refWidth))

def onlyBoxes (hs : List C4H) : Prop := ∀ h ∈ hs, h ≠ .unroll

def Transfer (b M n k : ℕ) (c : Code) (E : List ℕ) (t : C4T) (T : ℕ) : Prop :=
  ∀ x, x ≤ bx (box b E) → Cert (compile c) (layout (lift b M) n k x)
    (layout (lift b M) n k (tAp (transform b t) x)) T

theorem output_box (hb : 0 < b) {t : C4T} {E E' : List ℕ}
    (h : tAp t (bx E) ≤ bx E') {x} (hx : x ≤ bx (box b E)) :
    tAp (transform b t) x ≤ bx (box b E') := by
  intro i
  rw [bx_box]
  exact (mapped_output hb _ (fun r => (hx r).trans_eq (bx_box ..)) i).trans (mono hb (h i))

theorem seq_transfer {p q : Code} {t u : C4T} {E I : List ℕ} {P Q : ℕ}
    (hb : 0 < b) (ho : tAp t (bx E) ≤ bx I)
    (hp : Transfer b M n k p E t P) (hq : Transfer b M n k q I u Q) :
    Transfer b M n k (.seq p q) E (tcomp t u) (P+Q) := by
  intro x hx
  exact ((hp x hx).seq (hq _ (output_box hb ho hx))).mono le_rfl (layout_mono _ _ _ (comp_bound hb t u x)) le_rfl

private theorem if_transfer (hb : 0 < b) (i : Fin 64) {p q : Code} {E : List ℕ} {t u : C4T} {P Q : ℕ}
    (hp : Transfer b M n k p E t P) (hq : Transfer b M n k q E u Q) :
    Transfer b M n k (.ifb i p q) E (tjoin E t u) (max P Q + 1) := by
  intro x hx
  have j := join_bound hb E t u x hx
  exact (hp x hx |>.mono le_rfl (layout_mono _ _ _ j.1) le_rfl).ifBit (tR i)
    ((hq x hx).mono le_rfl (layout_mono _ _ _ j.2) le_rfl)

private theorem rep_transfer (d : Dimensions b M N K n k) (c : Fin 64) (p : Code)
    (E B : List ℕ) (t : C4T) (R T : ℕ)
    (hR : E.getD c.val 0 = R) (hE : E.length = 64) (ok : loopOK t R = true)
    (hc : chk (boxV (tloop t B R) E) B M = true)
    (hp : Transfer b M n k p B t T) :
    Transfer b M n k (.rep c p) E (tloop t B R) ((lift b M)*(2*lift b M+T+4)+2) := by
  intro x hx
  obtain ⟨hg,hm⟩ := chk_sound hc
  rw [bx_boxV _ _ hE] at hg
  let V (j : ℕ) := tAp (tloop (transform b t) (box b B) j) x
  have final_le : V (lift b R) ≤ tAp (transform b (tloop t B R)) x := loop_bound d.positive t B R ok x
  have enclosed : V (lift b R) ≤ bx (box b B) := final_le.trans (output_box d.positive hg hx)
  have monotoneV : Monotone V := by
    intro i j hij r
    dsimp only [V]; rw [tAp_tloop,tAp_tloop]; exact loop_mono_R _ _ _ hij x
  have enclosedAt (j) (hj : j ≤ lift b R) := (monotoneV hj).trans enclosed
  have maxCap (i : Fin 64) : bx (box b B) i ≤ lift b M := by rw [bx_box]; exact mono d.positive (hm i)
  have initial : x ≤ V 0 := fun r => by dsimp only [V]; rw [tAp_tloop]; exact loop_ge _ _ _ _ x
  have lim : R ≤ M := by
    have le := (loop_ge (tget t c.val) c B R (bx E)).trans (by simpa only [tAp_tloop] using hg c)
    exact hR.symm.trans_le (le.trans (hm c))
  have physical := rep_family c p (fun j => layout (lift b M) n k (V j)) (lift b R) T
    (layout (lift b M) n k x) (layout_mono _ _ _ initial)
    (by rw [layout_register, ← hR]; exact (hx c).trans_eq (bx_box ..))
    (fun j hj => (hp (V j) (enclosedAt j hj.le)).mono (tailB_le _ _)
      (layout_mono _ _ _ (loop_step (transform b t) (box b B) j x (enclosedAt j hj.le))) le_rfl)
    (lift b M) (fun j hj => SigabaNeo.Tape.Prog.supB_le_of (d.inputs (fun i => (enclosedAt j hj.le i).trans (maxCap i))).top)
    (fun j hj => layout_mono _ _ _ (monotoneV hj))
  exact physical.mono le_rfl (layout_mono _ _ _ final_le) (by gcongr; exact mono d.positive lim)

private theorem env_top (d : Dimensions b M N K n k) {x E} (hx : x ≤ bx (box b E))
    (hE : ∀ i, bx E i ≤ M) : ∀ i, x i ≤ lift b M :=
  fun i => (hx i).trans ((bx_box ..).trans_le (mono d.positive (hE i)))

private theorem app_entry (b : ℕ) (E : List ℕ) (d s : Fin 64) :
    entry b (appE d s E) = appE d s (box b E) := by
  have hh := bx_box b E s
  simp only [bx,List.getD_eq_getElem?_getD] at hh
  by_cases hd : d=s <;> simp [appE,hd,entry,hh,small b (by decide : 2 ≤ 64)]

theorem code_transfer (d : Dimensions b M N K n k) (c : Code) :
    ∀ E hs r, an M N K c E hs = some r → E.length = 64 → (∀ i, bx E i ≤ M) → onlyBoxes hs →
    onlyBoxes r.hs ∧ Transfer b M n k c E r.t (codeClock c (lift b M)) := by
  induction c with
  | seq p q ip iq =>
    intro E hs r h h64 hE boxes
    simp only [an] at h
    split at h <;> try (solve | simp at h)
    rename_i u hu
    split at h <;> try (solve | simp at h)
    rename_i v hv
    simp only [Option.some.injEq] at h; subst r
    have ref := an_sound d.refWord d.refDegree d.refWidth d.refPos p E hs u hu h64 hE
    obtain ⟨uB,up⟩ := ip _ _ _ hu h64 hE boxes
    obtain ⟨vB,vp⟩ := iq _ _ _ hv ref.1 ref.2.1 uB
    exact ⟨vB, seq_transfer d.positive (ref.2.2 _ le_rfl).1 up vp⟩
  | ifb i p q ip iq =>
    intro E hs r h h64 hE boxes
    simp only [an] at h
    split at h <;> try (solve | simp at h)
    rename_i u hu
    split at h <;> try (solve | simp at h)
    rename_i v hv
    split_ifs at h with htop
    simp only [Option.some.injEq] at h; subst r
    obtain ⟨uB,up⟩ := ip _ _ _ hu h64 hE boxes
    obtain ⟨vB,vp⟩ := iq _ _ _ hv h64 hE uB
    exact ⟨vB,if_transfer d.positive i up vp⟩
  | rep i p ip =>
    intro E hs r h h64 hE boxes
    simp only [an] at h
    cases hd : hs.headD (.box []) with
    | unroll =>
      cases hs with
      | nil => simp at hd
      | cons a tail => exact False.elim (boxes a List.mem_cons_self (by simpa using hd))
    | box overrides =>
      simp only [hd] at h
      split at h <;> try (solve | simp at h)
      rename_i u hu
      split_ifs at h with check
      simp only [Option.some.injEq] at h; subst r
      obtain ⟨ok,hc⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨uB,up⟩ := ip _ _ _ hu (mkBox_length _ _ h64) (chk_sound hc).2
        (fun v hv => boxes v (List.mem_of_mem_tail hv))
      exact ⟨uB,rep_transfer d i p _ _ _ _ _ rfl h64 ok hc up⟩
  | op o dest src count =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have ht := env_top d hx hE
    have v := RedKeyT.rktOpU _ _ _ _ x (d.inputs ht) o dest src count (ht count)
    have low := d.degree.trans (mono d.positive d.refDegree)
    have wid := d.width.trans (mono d.positive d.refWidth)
    simp only [transform,List.map_cons,List.map_nil,tAp_one,entry,C4E.ev,Option.map_none,codeClock]
    exact v.mono le_rfl (layout_mono _ _ _ (update_le_update_iff.mpr ⟨d.word,fun _ _ => le_rfl⟩))
      (by unfold operationBound; gcongr)
  | app dest src =>
    intro E hs r h h64 hE boxes
    simp only [an] at h; split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have ht := env_top d hx hE
    have xs := (hx src).trans_eq (bx_box ..)
    have xd := (hx dest).trans_eq (bx_box ..)
    have room := ((Nat.add_le_add xd xs).trans (add d.positive _ _)).trans (mono d.positive hc)
    have v := layout_append _ _ _ x (d.inputs ht).top dest src room
    simp only [transform,List.map_cons,List.map_nil,app_entry,tAp_one,codeClock]
    exact v.mono le_rfl (layout_mono _ _ _ (update_le_update_iff.mpr
      ⟨appE_ev dest src (box b E) x hx,fun _ _ => le_rfl⟩)) (by unfold appendAllowance; gcongr; exact ht _)
  | cp dest src =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have v := layout_copy_update _ _ _ x (d.inputs (env_top d hx hE)).top dest src
    simpa [transform,entry,tAp_one,C4E.ev,codeClock] using v
  | clr dest =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have v := layout_clear_update _ _ _ x (d.inputs (env_top d hx hE)).top dest
    simpa [transform,entry,tAp_one,C4E.ev,codeClock] using v
  | eqb f i j =>
    intro E hs r h h64 hE boxes
    simp only [an] at h
    split_ifs at h with hd
    · simp only [Option.some.injEq] at h; subst r
      refine ⟨boxes,fun x hx => ?_⟩
      have v := compile_eqb_overlap f i j hd _ _ (d.inputs (env_top d hx hE)).top
      simpa [transform,tAp_nil,codeClock,Nat.mul_add] using v
    · simp only [Option.some.injEq] at h; subst r
      refine ⟨boxes,fun x hx => ?_⟩
      have v := compile_eqb_cert f i j hd _ _ (d.inputs (env_top d hx hE)).top
      rw [← layout_update] at v
      simpa [transform,entry,tAp_one,C4E.ev,codeClock,Nat.mul_add] using v
  | tl i =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    simpa [transform,tAp_nil,codeClock] using layout_tail _ _ _ x (d.inputs (env_top d hx hE)).top i
  | nop =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    simpa [transform,tAp_nil,codeClock,Nat.mul_add] using compile_nop _ _ (d.inputs (env_top d hx hE)).top
  | mv i j u =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have hi := d.inputs (env_top d hx hE)
    simp only [transform,List.map_nil,tAp_nil,codeClock]
    by_cases hd : i = j ∨ i = u ∨ j = u
    · exact (compile_mv_overlap i j u hd _ _ hi.top).mono le_rfl le_rfl (by unfold moveAllowance; nlinarith)
    · exact layout_move _ _ _ x hi i j u hd

  | drop i u =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have hi := d.inputs (env_top d hx hE)
    simp only [transform,List.map_nil,tAp_nil,codeClock]
    by_cases hd : i = u
    · subst u
      exact (compile_drop_self i _ _ hi.top).mono le_rfl le_rfl (by unfold moveAllowance; nlinarith)
    · exact layout_drop _ _ _ x hi i u hd

  | mvR i j =>
    intro E hs r h h64 hE boxes
    simp only [an,Option.some.injEq] at h; subst r
    refine ⟨boxes,fun x hx => ?_⟩
    have hi := d.inputs (env_top d hx hE)
    simp only [transform,List.map_nil,tAp_nil,codeClock]
    by_cases hd : i = j
    · subst j
      exact (compile_mvR_self i _ _ hi.top).mono le_rfl le_rfl (by unfold moveAllowance; nlinarith)
    · exact layout_moveR _ _ _ x hi i j hd

end AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
