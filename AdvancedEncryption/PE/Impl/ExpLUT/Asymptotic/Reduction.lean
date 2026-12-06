import PE.Impl.ExpLUT.Prog.RedKeyTFront
import PE.Impl.ExpLUT.Asymptotic.Machines
import PE.Impl.ExpLUT.AH.RedCompsR
import PE.Impl.ExpLUT.Prog.RedKeyPktExec
import PE.Impl.ExpLUT.Prog.RedSetupP
import PE.Impl.ExpLUT.Prog.AuthWX
import PE.Impl.RingBTVW.Prog.KeyPTime

/-! # The compiled reduction on the growing ExpLUT parameters -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Encode SigabaNeo.Lattices
open Cslib Cslib.Probability Prog AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open AdvancedEncryption.PE.Generic
open AdvancedEncryption.RingBTVW.Prog (clearL wf_clearL law_clearL lenBoundT_clearL_le)
open RedKeyMid RedKeyPkt RedKeyM

private theorem ring_room (n : ℕ) : 2^22 ≤ (dims n).N :=
  (Nat.le_mul_of_pos_right _ (show 0 < (n+1)^2 by positivity)).trans (ring_degree_lower n)

@[instance_reducible] noncomputable def reductionConfig (n : ℕ) : ReductionConfig where
  D := dims n
  bits := boxBits n
  radius := acceptRadius n
  box := keyBox n
  address := rfl
  spacious := by have := ring_room n; change 2^14 * 128 ≤ 2*(dims n).N; omega
  degree := by have := ring_room n; omega
  address_mod := (Nat.pow_le_pow_right (by decide) (show 22 ≤ boxBits n by unfold boxBits; omega)).trans (key_bounds n).1
  address_bits := by change 22 < modulusBits n; unfold modulusBits; omega
  box_mod := (key_bounds n).1
  box_bits := (key_bounds n).2.1
  diameter := (key_bounds n).2.2.1
  double_box := (key_bounds n).2.2.2.1
  count_mod := (key_bounds n).2.2.2.2
  box_eq := keyBox_def n

private noncomputable def handlersAt [cfg : ReductionConfig] (I : Impl PE.sig) (hEval : I.machine .eval = evalMachineX)
    (e : ℕ) (he : e < cfg.D.K) (room : 2^22 ≤ 2*cfg.D.N) := by
  let D := cfg.D
  let χfl := floodR D e
  let kb := cfg.box
  let cd := w8Codes (rawEnc D)
  let sp := spS D kb predLen (rawF D) (rawSetup D χfl) I χfl (instR D [])
  let R := 245
  have h38 : 38 ≤ R := by decide
  have h14 : 14 ≤ R := by decide
  have hpkt : PktOk (pktC D) :=
    ⟨fun r hr => pktC_keeps D r hr, fun σ C hC w h0 h1 h2 h4 =>
      exec_pktC D room σ _ _ C hC w h0 h1 h2 h4⟩
  exact (show Comps R cd sp (setupR D (rawSetup D χfl) (instR D)) (IWR D) (fun _ => True) from
    { setupP := setupRX D h38 e
      pubP := RedPubP.pubP D
      keyP := RedKeyT.rkKeyPT (mid (pkOf (pktC D)))
      authP := authWX h14
      chalP := RedChal.chalP D
      wf_setup := wf_setupRX h38 _
      wf_pub := RedPubP.wf_pubP
      wf_key := RedKeyT.wf_rkKeyPT (wf_mid (wf_pkOf (wf_pktC D)))
      wf_auth := wf_authWX h14
      wf_chal := RedChal.wf_chalP
      law_setup := law_setupRX h38 he
      ok_setup := fun _ _ _ _ _ => trivial
      law_pub := fun σ _ => RedPubP.law_pubP (D := cfg.D) cfg.degree cfg.spacious (by rw [cfg.address]; decide) σ
      law_key := fun σ C _ => RedKeyT.law_rkKeyPT (rkMidOk_pkOf hpkt) σ C
      law_auth := law_authWX h14 (impl := I) hEval
      law_chal := fun σ μ _ => RedChal.law_chal_spS (D := cfg.D) (by rw [cfg.address]; decide) (by rw [cfg.address]; decide) cfg.spacious kb predLen I χfl (instR D []) σ μ })

private noncomputable def handlers (n : ℕ) :=
  @handlersAt (reductionConfig n) (internalImpl n) rfl (floodBits n)
    (by change floodBits n < modulusBits n; unfold floodBits modulusBits; omega)
    (by change 2^22 ≤ 2*(dims n).N; have := ring_room n; omega)

noncomputable def keyHandler (n : ℕ) : XProg 247 := (handlers n).keyP

def scratchTapes := (List.finRange 247).filter (fun t => t ≠ 0)
def finish (p : XProg 247) := p.seq (clearL scratchTapes)

private theorem clean (w : List Bool) :
    (clearL scratchTapes).law (io2 (R := 245) w [] []) = PMF.pure (io2 (R := 245) w [] []) := by
  rw [law_clearL]
  congr 1
  funext t
  by_cases ht : t = 0
  · subst t; simp [scratchTapes]
  · have h0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp [scratchTapes, ht, io2_apply, h0]

private theorem clean_map {α : Type} (p : PMF α) (f : α → List Bool) :
    (p.map (fun a => io2 (R := 245) (f a) [] [])).bind (clearL scratchTapes).law =
      p.map fun a => io2 (R := 245) (f a) [] [] := by
  rw [PMF.bind_map]
  simp only [Function.comp_def, clean]
  rfl

private def finishHandlers {U : Universe} {σ : Type} {cd : Codes U σ} {sp : Generic.Spec U σ}
    {sw : List Bool → U.Attr → PMF σ} {iw : List Bool → Prop} {ok : σ → Prop}
    (cs : Comps 245 cd sp sw iw ok) : Comps 245 cd sp sw iw ok where
  setupP := finish cs.setupP
  pubP := finish cs.pubP
  keyP := finish cs.keyP
  authP := finish cs.authP
  chalP := finish cs.chalP
  wf_setup := ⟨cs.wf_setup, wf_clearL _⟩
  wf_pub := ⟨cs.wf_pub, wf_clearL _⟩
  wf_key := ⟨cs.wf_key, wf_clearL _⟩
  wf_auth := ⟨cs.wf_auth, wf_clearL _⟩
  wf_chal := ⟨cs.wf_chal, wf_clearL _⟩
  law_setup w x hw := by rw [finish, XProg.law_seq, cs.law_setup w x hw]; exact clean_map _ _
  ok_setup := cs.ok_setup
  law_pub σ h := by rw [finish, XProg.law_seq, cs.law_pub σ h, PMF.pure_bind, clean]
  law_key σ c h := by rw [finish, XProg.law_seq, cs.law_key σ c h]; exact clean_map _ _
  law_auth c x := by rw [finish, XProg.law_seq, cs.law_auth c x, PMF.pure_bind, clean]
  law_chal σ μ h := by rw [finish, XProg.law_seq, cs.law_chal σ μ h]; exact clean_map _ _

private theorem len_finish (p : XProg 247) (l : Fin 247 → ℕ) :
    lenBoundT (finish p) l ≤ io2 (R := 245) (lenBoundT p l 0) 0 0 := by
  intro t
  apply (lenBoundT_clearL_le scratchTapes (lenBoundT p l) t).trans
  by_cases ht : t = 0
  · subst t; simp [scratchTapes, io2_apply]
  · simp [scratchTapes, ht]

noncomputable def serializedSize (n : ℕ) :=
  lenBoundT (setupRX (dims n) (R := 245) (by decide) (floodBits n))
    (io2 (stateBound (w8Codes (rawEnc (dims n))) (WR (dims n))) 128 0) 0

noncomputable def rawComponents (n : ℕ) :
    RawComps (dims n) (keyBox n) predLen (internalImpl n) (floodR (dims n) (floodBits n)) where
  R := 245
  Ok := fun _ => True
  cs := finishHandlers (handlers n)
  cb := {
    Ssig := serializedSize n
    Lp := lenBoundT (RedPubP.pubP (dims n)) (io2 (serializedSize n) 0 0) 0
    Lk := _
    La := _
    Lc := lenBoundT (RedChal.chalP (dims n))
      (io2 (sigBound (w8Codes (rawEnc (dims n))) (WR (dims n))) 1 0) 0
    len_setup := len_finish _ _
    len_pub := len_finish (RedPubP.pubP (dims n)) _
    len_key := len_finish _ _
    len_auth := len_finish _ _
    len_chal := len_finish (RedChal.chalP (dims n)) _ }

/-- All handlers, the challenge decoder and their length certificates at this index. -/
noncomputable def components (n : ℕ) :=
  (rawComponents n).toRedComps _ le_rfl

end AdvancedEncryption.ExpLUT.Asymptotic
