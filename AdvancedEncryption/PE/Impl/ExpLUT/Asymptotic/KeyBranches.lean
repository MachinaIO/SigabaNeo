import PE.Impl.ExpLUT.Asymptotic.KeyTapeBudget

/-! Resource bounds for entering the key VM and emitting the canonical rejected key. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

def entryClock (M : ℕ) := (105*(M+1)+3)*(2*M+5) + (2*M+5)

theorem entry_cert (D : Dims) (M : ℕ) (c : Capacity M D.N D.K) (a : Fin 105 → ℕ) (ha : ∀ t, a t ≤ M) :
    Cert (KeyCore.enterP D) a (layout M D.N D.K (fun _ => M)) (entryClock M) := by
  have h := preResult_inputs M D.N D.K a ha c.degree c.width c.ring
  have p := (cert_vmPre M D.N D.K a ha c.degree c.width c.ring).mono le_rfl
    (le_layout M D.N D.K (fun _ => M) _ h.top h.templateK h.templateN h.zeros.le h.ones (fun r => h.top (tR r))) le_rfl
  have g := layout_inputs M D.N D.K (fun _ => M) (fun _ => le_rfl) c.ring c.degree c.width
  exact p.seq (layout_copy M D.N D.K (fun _ => M) g.top rCs 1 le_rfl)

def rejectClock (M : ℕ) := entryClock M + (inputClock M + ((2*M+5)+
  ((32*M+4)*(2*M+5)+((2*(M+M)+5)+appendAllowance (M+M))))) + 107*(2*(M+M)+5)

theorem reject_cert (D : Dims) (M : ℕ) (c : Capacity M D.N D.K)
    (hp : codecSize (mpkEnc D) ≤ M) (ht : codecSize (matE D (Wb D) (Fin D.K)) ≤ M)
    (hk : codecSize (keyEnc D) ≤ M) (a : Fin 105 → ℕ) (ha : ∀ t, a t ≤ M) :
    Cert (KeyCore.invalidP D) a (outputBounds (M+M)) (rejectClock M) := by
  let b : Fin 64 → ℕ := Function.update (fun _ => M) rB1 1
  have hm : 1 ≤ M := by have := c.table; omega
  have hb : ∀ r, b r ≤ M := by intro r; simp only [b, Function.update_apply]; split_ifs <;> omega
  have he := entry_cert D M c a ha
  have hi := layout_inputs M D.N D.K (fun _ => M) (fun _ => le_rfl) c.ring c.degree c.width
  have hj := layout_inputs M D.N D.K b hb c.ring c.degree c.width
  have loaded := keyInputResult_inputs D M D.N D.K _ hi hm hp ht
  have leLoaded : keyInputResult D M (layout M D.N D.K (fun _ => M)) ≤ layout M D.N D.K b := by
    apply le_layout _ _ _ _ _ loaded.top loaded.templateK loaded.templateN loaded.zeros.le loaded.ones
    intro r
    by_cases hr : r = rB1
    · subst r; simp [b, keyInputResult_bit]
    · simpa only [b, Function.update_of_ne hr] using loaded.top (tR r)
  have p0 := (input_cert D M hm hp ht _ hi.top).mono le_rfl leLoaded le_rfl
  have p1 := layout_copy M D.N D.K b hj.top 14 17 (by simp [b])
  have p2 := (layout_nat_update M D.N D.K b hj 19 rB1 (by decide) _ (by simp [b]) hk).mono
    le_rfl (layout_mono _ _ _ (cap_update_le b 19 _ (by simpa [b] using hk))) le_rfl
  have h2 : M ≤ M+M := by omega
  have hj2 := layout_lift_inputs _ _ _ _ b h2 hj
  have hs : b 14 + b 19 ≤ M+M := by simp [b]
  have p3 := (compile_packKeyC (M+M) D.N D.K b hj2 hs).mono (layout_lift _ _ _ _ b h2) le_rfl le_rfl
  have p := compile_invalidKeyC_of_parts D _ _ _ _ _ _ _ p0 p1 p2 p3
  have ho := hj2.update_layout 0 _ hs
  have q := cert_vmPost (M+M) (layout (M+M) D.N D.K (packedResult b)) ho.top
  have e : layout (M+M) D.N D.K (packedResult b) 41 = M+M := by
    change packedResult b 0 = _
    simp [packedResult,b]
  rw [e] at q
  apply (he.seq (p.seq q)).mono le_rfl le_rfl
  unfold rejectClock
  have heq : (32*codecSize (keyEnc D)+4)*(2*M+5) ≤ (32*M+4)*(2*M+5) := by gcongr
  omega

end AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
