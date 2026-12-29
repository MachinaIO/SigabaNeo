import PE.ExpLUT.ReductionKeyTrapFinishTest
import PE.ExpLUT.ReductionKeyTrapFinishWord

/-!
# Completing one box-rejection attempt

The circuit always executes the mask and both unpackings. On rejection the same buffers
encode the zero key, with the public key and the padding unchanged.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle Samplers

variable {C : Consts} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    {env : String → ℕ} {F : String → List ℕ} {σ : Registers C.D}
    {x : PI C.D → Rg C.D} {z : ZI C.D → Rg C.D}

private abbrev resultKey (C : Consts) (x : PI C.D → Rg C.D) (z : ZI C.D → Rg C.D) : Keyt C.D :=
  keyOfOutput (if x ∈ Small C.S C.κ then some (x, z) else none)

private theorem masked (hk : σ .key = keyF C.D (assemble x z)) :
    (fun r ↦ if guardBit (passed C (σ .key) (2 ^ C.D.b)) = 0 then 0 else σ .key r) =
      keyF C.D (resultKey C x z) := by
  funext r
  rw [hk]
  by_cases hx : x ∈ Small C.S C.κ
  · simp [guardBit, passed_small, resultKey, hx, keyOfOutput]
  · simp [guardBit, passed_small, resultKey, hx, keyOfOutput]
    exact (KGC2.keyF_zero C.D r).symm

private abbrev maskKey (C : Consts) : Node :=
  .call ⟨Mask, Mask.tm⟩ [.mul (oc C "KC") (oc C "N"), oc C "K"]
      [atZero "r.bok", start .key] [start .key]

private theorem maskRun (hf : KFits C F) (hr : KRep C F σ)
    (hk : σ .key = keyF C.D (assemble x z))
    (hb : F "r.bok" = [guardBit (passed C (σ .key) (2 ^ C.D.b))]) :
    let f := keyF C.D (resultKey C x z)
    let G := Function.update F KB.key.name (rlist C.D.N C.D.K (KC C.D) f)
    Node.run (rcircuit C A kA a) kA HB (maskKey C) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C G ++ s.prefixed ap) ∧ KFits C G := by
  have hs := safe_finish C kA env
  simp only [finish, SafeAll] at hs
  refine replaceBuffer (b := KB.key.name) (op := ⟨Mask, Mask.tm⟩)
    (ps := [.mul (oc C "KC") (oc C "N"), oc C "K"]) (ins := [atZero "r.bok", start .key])
    hs.2.2.1 hf rfl ?_ ?_
  · change Mask.meaning [C.oenv "KC" * C.oenv "N", C.oenv "K"]
      [((F "r.bok").drop 0).take 1, ((F KB.key.name).drop 0).take (C.oenv "KC" * C.oenv "N")]
      [] = _
    rw [oe_KC, oe_N, oe_K, List.drop_zero, List.drop_zero, hb, List.take_succ_cons,
      List.take_zero, hr .key, KB.len, List.take_of_length_le (length_rlistE _ _ _ _).le,
      KGC2.meaning_Mask, masked hk]
  · rw [kb_len_F hr, length_rlistE]
    rfl

/-- The test bit selects the accepted key or the zero key before encoding the answer. -/
theorem finishRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
    (env : String → ℕ) {F : String → List ℕ} {σ : Registers C.D} {m : MPKt C.D C.κ}
    {x : PI C.D → Rg C.D} {z : ZI C.D → Rg C.D}
    (hκ : 1 ≤ C.κ) (hF : KFits C F) (hrep : KRep C F σ)
    (hm : ListAt C.D (σ .mpk) (mpkList m)) (hk : σ .key = keyF C.D (assemble x z))
    (hans : F "r.ans" = List.replicate C.Lans 0) :
    KEx C A kA a s (finish C) env F fun G ↦ KFits C G ∧
      (∀ y, y ∉ trapNames → G y = F y) ∧ G "r.ans" = fit C.Lans (bitsToNats
        (skWord C.D m (keyOfOutput (if x ∈ Small C.S C.κ then some (x, z) else none)))) := by
  obtain ⟨G, e₁, hG, hu, hb⟩ := checkRun A kA a s env hF hrep
  have hrg := keepRegisters hrep hu
  let f := keyF C.D (resultKey C x z)
  let H := Function.update G KB.key.name (rlist C.D.N C.D.K (KC C.D) f)
  obtain ⟨e₂, hH⟩ := maskRun (A := A) (kA := kA) (a := a) (s := s) (env := env) hG hrg hk hb
  have hrepr : KRep C H (Function.update σ .key f) := krep_upd hrg .key f
  have hmpk : ListAt C.D ((Function.update σ .key f) .mpk) (mpkList m) := by
    rw [Function.update_of_ne (by decide)]
    exact hm
  have hans' : H "r.ans" = List.replicate C.Lans 0 := by
    unfold H
    rw [Function.update_of_ne (by decide), hu _ (by decide) (by decide), hans]
  obtain ⟨R, e₃, hR, hu', hout⟩ := wordRun A kA a s env (k := resultKey C x z) hκ hH hrepr
    hmpk (Function.update_self ..) hans'
  refine ⟨R, ?_, hR, ?_, hout⟩
  · rw [show finish C = (finish C).take 2 ++ maskKey C :: (finish C).drop 3 from rfl,
      Node.runAll_append, e₁, pure_bind, Node.runAll_cons, e₂, pure_bind, e₃]
  · intro y hy
    have h1 : y ≠ KB.key.name := by rintro rfl; exact hy (by decide)
    have h2 : y ≠ "r.bok" := by rintro rfl; exact hy (by decide)
    have h3 : y ≠ "r.tok" := by rintro rfl; exact hy (by decide)
    exact (hu' y hy).trans ((Function.update_of_ne h1 _ _).trans (hu y h2 h3))

end AdvancedCryptography.ExpLUT.Red.Key.Trap

end
