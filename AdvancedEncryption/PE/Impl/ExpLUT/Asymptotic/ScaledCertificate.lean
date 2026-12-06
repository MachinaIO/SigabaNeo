import PE.Impl.ExpLUT.Asymptotic.ScaledCode

/-! Whole-program certificates with parameterized unary constants and bit templates. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM Cslib
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.ExpLUT.Prog.RedKeyC4 AdvancedEncryption.ExpLUT.Prog.RedKeyC3M

inductive ACRealizes (b : ℕ) : AC → Code → Prop
  | c (c : Code) : ACRealizes b (.c c) c
  | nat (r u : Fin 64) (v actual : ℕ) (bound : actual ≤ lift b v) :
      ACRealizes b (.nat r u v) (natC r u actual)
  | s {p q c d} : ACRealizes b p c → ACRealizes b q d → ACRealizes b (.s p q) (.seq c d)

inductive ADRealizes (b : ℕ) : AD → Code → Prop
  | a {a c} : ACRealizes b a c → ADRealizes b (.a a) c
  | tw (r : Fin 64) (v : ℕ) (w : TemplateWord) (bound : w.value.length ≤ lift b v) :
      ADRealizes b (.tw r v) (w.code r)
  | s {p q c d} : ADRealizes b p c → ADRealizes b q d → ADRealizes b (.s p q) (.seq c d)

def acClock : AC → ℕ → ℕ
  | .c c,M => codeClock c M
  | .nat ..,M => (32*M+4)*(2*M+5)
  | .s p q,M => acClock p M + acClock q M

def adClock : AD → ℕ → ℕ
  | .a a,M => acClock a M
  | .tw ..,M => (32*M+6)*(2*M+5)
  | .s p q,M => adClock p M + adClock q M

theorem polynomial_acClock (a : AC) {m} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => acClock a (m n)) := by
  induction a with
  | c c => exact polynomial_codeClock c hm
  | nat i j v => simp only [acClock]; fun_prop
  | s _ _ ih jh => exact ih.add jh

theorem polynomial_adClock (a : AD) {m} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => adClock a (m n)) := by
  induction a with
  | a a => exact polynomial_acClock a hm
  | tw i v => simp only [adClock]; fun_prop
  | s _ _ ih jh => exact ih.add jh

private theorem ac_reference : ∀ ac : AC, ∃ c, AC.Er ac c
  | .c c => ⟨_,.c c⟩
  | .nat r u v => ⟨_,.nat r u v 0 (Nat.zero_le _)⟩
  | .s p q => by
    obtain ⟨_,hp⟩ := ac_reference p
    obtain ⟨_,hq⟩ := ac_reference q
    exact ⟨_,.s hp hq⟩

private theorem ad_reference : ∀ a : AD, ∃ c, AD.Er a c
  | .a a => by obtain ⟨_,h⟩ := ac_reference a; exact ⟨_,.a h⟩
  | .tw r v => ⟨_,.tw r v (.zeros 0) (by simp [TemplateWord.value])⟩
  | .s p q => by
    obtain ⟨_,hp⟩ := ad_reference p
    obtain ⟨_,hq⟩ := ad_reference q
    exact ⟨_,.s hp hq⟩

private theorem positive_cap {b M N K n k} (d : Dimensions b M N K n k) : 1 ≤ lift b M :=
  d.refPos.trans (extens d.positive _)

private theorem box_get (b : ℕ) (E : List ℕ) (i : Fin 64) : (box b E).getD i.val 0 = lift b (E.getD i.val 0) :=
  bx_box b E i

private theorem ac_transfer {b M N K n k} (d : Dimensions b M N K n k) {ac c} (hcode : ACRealizes b ac c) :
    ∀ E hs r, anA M N K ac E hs = some r → E.length = 64 → (∀ i, bx E i ≤ M) → onlyBoxes hs →
    onlyBoxes r.hs ∧ Transfer b M n k c E r.t (acClock ac (lift b M)) := by
  induction hcode with
  | c c => exact fun E hs r => code_transfer d c E hs r
  | nat i u v actual bound =>
    intro E hs r h len top boxes
    simp only [anA] at h; split_ifs at h with ck
    obtain ⟨ne,hu,hv⟩ := ck
    simp only [Option.some.injEq] at h; subst r
    have newcheck : i ≠ u ∧ (box b E).getD u.val 0 ≤ 1 ∧ lift b v ≤ lift b M :=
      ⟨ne,by rw [box_get,small _ (by omega : E.getD u.val 0 ≤ 64)]; exact hu,mono d.positive hv⟩
    have ref := anA_sound (d.word.trans (mono d.positive d.refWord))
      (d.degree.trans (mono d.positive d.refDegree)) (d.width.trans (mono d.positive d.refWidth))
      (positive_cap d) _ _ (.nat i u (lift b v) actual bound) (box b E) hs _
      (by simp only [anA,if_pos newcheck]; rfl) (by simp [box,len]) (fun r => (bx_box ..).trans_le (mono d.positive (top r)))
    refine ⟨boxes,fun x hx => ?_⟩
    have cert := (ref.2.2 x hx).2
    apply cert.mono le_rfl _ (Nat.mul_le_mul_right _ (by have := newcheck.2.2; omega))
    simp [transform,entry]
  | @s p q cp cq h1 h2 ip iq =>
    intro E hs r h len top boxes
    simp only [anA] at h
    split at h <;> try (solve | simp at h)
    rename_i u hu
    split at h <;> try (solve | simp at h)
    rename_i v hv
    simp only [Option.some.injEq] at h; subst r
    obtain ⟨c0,h0⟩ := ac_reference p
    have ref := anA_sound d.refWord d.refDegree d.refWidth d.refPos p c0 h0 E hs u hu len top
    obtain ⟨uB,up⟩ := ip _ _ _ hu len top boxes
    obtain ⟨vB,vp⟩ := iq _ _ _ hv ref.1 ref.2.1 uB
    exact ⟨vB,seq_transfer d.positive (ref.2.2 _ le_rfl).1 up vp⟩

private theorem ad_transfer {b M N K n k} (d : Dimensions b M N K n k) {ad c} (hcode : ADRealizes b ad c) :
    ∀ E hs r, anD M N K ad E hs = some r → E.length = 64 → (∀ i, bx E i ≤ M) → onlyBoxes hs →
    onlyBoxes r.hs ∧ Transfer b M n k c E r.t (adClock ad (lift b M)) := by
  induction hcode with
  | a h => exact fun E hs r => ac_transfer d h E hs r
  | tw i v w bound =>
    intro E hs r h len top boxes
    simp only [anD] at h; split_ifs at h with ck
    obtain ⟨h5,hf,hE5,hE38,hv⟩ := ck
    simp only [Option.some.injEq] at h; subst r
    have smallreg (i : Fin 64) (h : E.getD i.val 0 ≤ 1) : (box b E).getD i.val 0 ≤ 1 := by
      rw [box_get,small _ (by omega : E.getD i.val 0 ≤ 64)]; exact h
    have newcheck : i ≠ 5 ∧ i ≠ rB1 ∧ (box b E).getD 5 0 ≤ 1 ∧ (box b E).getD 38 0 ≤ 1 ∧ lift b v ≤ lift b M := And.intro h5 (And.intro hf (And.intro (smallreg 5 hE5)
      (And.intro (smallreg 38 hE38) (mono d.positive hv))))
    have cert := m3_sound_tw (d.word.trans (mono d.positive d.refWord)) (d.degree.trans (mono d.positive d.refDegree))
      (d.width.trans (mono d.positive d.refWidth)) (positive_cap d) i (lift b v) w bound (box b E) hs _
      (by simp only [anD,if_pos newcheck]; rfl) (by simp [box,len]) (fun r => (bx_box ..).trans_le (mono d.positive (top r)))
    refine ⟨boxes,fun x hx => ?_⟩
    apply ((cert.2.2 x hx).2).mono le_rfl _ (Nat.mul_le_mul_right _ (by have := mono d.positive hv; omega))
    simp [transform,entry,m3TwT]
  | @s p q cp cq h1 h2 ip iq =>
    intro E hs r h len top boxes
    simp only [anD] at h
    split at h <;> try (solve | simp at h)
    rename_i u hu
    split at h <;> try (solve | simp at h)
    rename_i v hv
    simp only [Option.some.injEq] at h; subst r
    obtain ⟨c0,h0⟩ := ad_reference p
    have ref := anD_sound d.refWord d.refDegree d.refWidth d.refPos p c0 h0 E hs u hu len top
    obtain ⟨uB,up⟩ := ip _ _ _ hu len top boxes
    obtain ⟨vB,vp⟩ := iq _ _ _ hv ref.1 ref.2.1 uB
    exact ⟨vB,seq_transfer d.positive (ref.2.2 _ le_rfl).1 up vp⟩

theorem c4_cert {b M N K n k} (d : Dimensions b M N K n k) {ac c E hs Eo T}
    (hcode : ACRealizes b ac c) (ok : c4Ok M N K ac E hs Eo T = true)
    (boxes : onlyBoxes hs) (x : Fin 64 → ℕ) (hx : x ≤ bx (box b E)) :
    Cert (compile c) (layout (lift b M) n k x) (layout (lift b M) n k (bx (box b Eo)))
      (acClock ac (lift b M)) := by
  unfold c4Ok at ok
  split at ok <;> try (solve | simp at ok)
  rename_i r hr
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨len,top⟩,le⟩,_⟩ := ok
  obtain ⟨c0,h0⟩ := ac_reference ac
  have ref := anA_sound d.refWord d.refDegree d.refWidth d.refPos ac c0 h0 E hs r hr len (topL_sound top)
  have result := (ac_transfer d hcode E hs r hr len (topL_sound top) boxes).2 x hx
  exact result.mono le_rfl (layout_mono _ _ _ (output_box d.positive
    ((ref.2.2 _ le_rfl).1.trans (leL_sound le)) hx)) le_rfl

theorem m3_cert {b M N K n k} (d : Dimensions b M N K n k) {ad c E hs Eo T}
    (hcode : ADRealizes b ad c) (ok : m3Ok M N K ad E hs Eo T = true)
    (boxes : onlyBoxes hs) (x : Fin 64 → ℕ) (hx : x ≤ bx (box b E)) :
    Cert (compile c) (layout (lift b M) n k x) (layout (lift b M) n k (bx (box b Eo)))
      (adClock ad (lift b M)) := by
  unfold m3Ok at ok
  split at ok <;> try (solve | simp at ok)
  rename_i r hr
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨len,top⟩,le⟩,_⟩ := ok
  obtain ⟨c0,h0⟩ := ad_reference ad
  have ref := anD_sound d.refWord d.refDegree d.refWidth d.refPos ad c0 h0 E hs r hr len (topL_sound top)
  have result := (ad_transfer d hcode E hs r hr len (topL_sound top) boxes).2 x hx
  exact result.mono le_rfl (layout_mono _ _ _ (output_box d.positive
    ((ref.2.2 _ le_rfl).1.trans (leL_sound le)) hx)) le_rfl

end AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
