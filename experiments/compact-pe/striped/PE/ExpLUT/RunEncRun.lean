import PE.ExpLUT.RunEncHead
import PE.ExpLUT.RunEncSamp
import PE.ExpLUT.RunEncPre
import PE.ExpLUT.RunEncLoop1
import PE.ExpLUT.RunEncLoop2
import PE.ExpLUT.RunEncLoop3
import PE.ExpLUT.RunEncTail

/-!
# Running `enc`: the whole run

The parts of `enc` put together: the body run on the input store draws the coins of the eight
samplers and ends with the framed ciphertext word of `ctFinal` (`run_encBody`); hence the law of
the program (`run_enc`) and `EncRunLaw`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-- A store that holds the buffers of the computation. -/
theorem inv_of {D : Dims} {κ : ℕ} {s : Store} {σ : RB → ℕ → Rg D} {mp : ℕ → Rg D} {sx : Rg D}
    {ct : ℕ → Rg D} (hrep : Rep D κ s σ) (hmp : σ .mpk = mp) (hone : σ .one = oneF D)
    (hsv : ∀ r < 2, σ .sv r = svF D sx r) (hct : ∀ r < Cc D κ, σ .ct r = ct r) :
    Inv D κ s s mp sx ct := by
  refine ⟨Function.update (Function.update σ .sv (svF D sx)) .ct ct, rep_congr hrep fun b r hr => ?_,
    ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · cases b <;> simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne]
    · exact hsv r hr
    · exact hct r hr
  · simp [hmp]
  · simp
  · simp [hone]
  · simp

theorem mpk_head {D : Dims} (f g : ℕ → Rg D) :
    Function.update (Function.update (fun _ _ => 0) RB.mpk f) RB.one g RB.mpk = f := by simp

section Body

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem attrV_lt (x : Growing.Attribute κ) : ∀ t < κ, attrV κ x t < 2 ^ 8 := by
  intro t ht
  simp only [attrV, ht, ↓reduceDIte]
  exact (x ⟨t, ht⟩).isLt

include hH0 in
/-- **The body of `enc`** on the input store. -/
theorem run_encBody (hS : 0 < S) (hs : Tiles.SplitCoins H) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool) :
    ((Node.run (explutCircuit S) κ H encBody (envG S κ) (encInit S κ (encIn S κ mpk x μ)) : m Store) >>=
        fun s' => ["eout"].mapM (Store.get s')) =
      H.coins (1 * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c0 =>
      H.coins (BC (dims S κ) * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c1 =>
      H.coins (J2 (dims S κ) * C2 (dims S κ) *
        ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c2 =>
      H.coins ((dims S κ).b * CD (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c3 =>
      H.coins (κ * C2 (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c4 =>
      H.coins (κ * CD (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c5 =>
      H.coins (C2 (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c6 =>
      H.coins (1 * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c7 =>
        pure [(bitsToNats (frameBits (ringsWord (dims S κ) ((List.range (Cc (dims S κ) κ)).map
          (ctFinal (dims S κ) κ S (fun r => (mpkList mpk).getD r 0) (attrV κ x) μ
            (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
              (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) c0 0))
            (blocksOf (dims S κ) (BC (dims S κ)) (Samplers.eta S κ + Samplers.eta S κ)
              (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)) c1)
            (blocksOf (dims S κ) (J2 (dims S κ) * C2 (dims S κ))
              (Samplers.eta S κ + Samplers.eta S κ) (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)) c2)
            (blocksOf (dims S κ) ((dims S κ).b * CD (dims S κ)) (floodBits S κ)
              (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c3)
            (blocksOf (dims S κ) (κ * C2 (dims S κ)) (floodBits S κ)
              (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c4)
            (blocksOf (dims S κ) (κ * CD (dims S κ)) (floodBits S κ)
              (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c5)
            (blocksOf (dims S κ) (C2 (dims S κ)) (floodBits S κ)
              (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c6)
            (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
              (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) c7 0))))))).toArray] := by
  obtain ⟨s1, h1, hrep1, ⟨XB, hxb, hXB⟩, hmu, hwC, heout, hav⟩ :=
    headStmt (κ := κ) (S := S) (H := H) (hH0 := hH0) hS mpk x μ
  obtain ⟨F, hF, heq⟩ := sampStmt κ S H hH0 hs s1 _ hrep1 (Function.update_self ..) hwC
  simp only [encBody, Node.run_seq, Node.runAll_append, bind_assoc]
  rw [h1]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [heq]
  congr 1; funext c0; congr 1; funext c1; congr 1; funext c2; congr 1; funext c3
  congr 1; funext c4; congr 1; funext c5; congr 1; funext c6; congr 1; funext c7
  obtain ⟨σ2, hrep2, hmp2, hone2, hsv2, hct2, hlk2⟩ := hF c0 c1 c2 c3 c4 c5 c6 c7
  have hnot : ∀ y : String, y = "xb" ∨ y = "mu" ∨ y = "wC" ∨ y = "eout" → ∀ b : RB, b.name ≠ y := by
    rintro y hy b
    rcases hy with rfl | rfl | rfl | rfl <;> cases b <;> decide
  have hlk : ∀ y : String, y = "xb" ∨ y = "mu" ∨ y = "wC" ∨ y = "eout" →
      (F c0 c1 c2 c3 c4 c5 c6 c7).lookup y = s1.lookup y := fun y hy => hlk2 y (hnot y hy)
  have inv2 := inv_of hrep2 (hmp2.trans (mpk_head _ _)) hone2 hsv2 hct2
  obtain ⟨s3, h3, inv3⟩ := preStmt κ S H hH0 _ _ _ _ _ (Schoolbook.secret_short _ _) inv2
  rw [h3]
  simp only [LawfulFailure.pure_eq, pure_bind, Node.runAll_cons, Node.runAll_nil, bind_assoc]
  obtain ⟨s4, h4, inv4⟩ := loop1Stmt κ S H hH0 _ _ _ _ _ (Schoolbook.secret_short _ _) inv3
  rw [h4]
  simp only [LawfulFailure.pure_eq, pure_bind]
  obtain ⟨s5, h5, inv5⟩ := loop2Stmt κ S H hH0 _ _ _ _ _ (Schoolbook.secret_short _ _) inv4
  rw [h5]
  simp only [LawfulFailure.pure_eq, pure_bind]
  obtain ⟨s6, h6, hl6, inv6⟩ := loop3Stmt (κ := κ) (S := S) (H := H) hH0 hS _ _ _ _ _ XB (attrV κ x) (hav.keep hlk2)
    ((hlk _ (Or.inl rfl)).trans hxb) hXB (attrV_lt κ x) (Schoolbook.secret_short _ _) inv5
  rw [h6]
  simp only [LawfulFailure.pure_eq, pure_bind]
  have hu6 : s6.lookup "mu" = s1.lookup "mu" :=
    (hl6 _ (hnot _ (.inr (.inl rfl))) (by decide)).trans (hlk _ (.inr (.inl rfl)))
  have hw6 : s6.lookup "wC" = s1.lookup "wC" :=
    (hl6 _ (hnot _ (.inr (.inr (.inl rfl)))) (by decide)).trans (hlk _ (.inr (.inr (.inl rfl))))
  have he6 : s6.lookup "eout" = s1.lookup "eout" :=
    (hl6 _ (hnot _ (.inr (.inr (.inr rfl)))) (by decide)).trans (hlk _ (.inr (.inr (.inr rfl))))
  obtain ⟨s7, h7, inv7⟩ := tailStmt κ S H hH0 _ _ _ _ _ μ
    (hu6.trans hmu) (Schoolbook.secret_short _ _) inv6
  rw [h7]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [endStmt κ S H hH0 _ _ _ _ _ (hw6.trans hwC)
    (he6.trans heout) inv7]
  simp only [ctFinal, Samplers.eta, LawfulFailure.pure_eq]

end Body

/-! ### The program -/

theorem shapes_enc (S κ : ℕ) : Program.shapes (explutCircuit S) κ ["ein", "xlen"] =
    [(envG S κ "Ein", 1), (1, envG S κ "Wl")] := by
  rw [Program.shapes_eq, List.map_cons, List.map_cons, List.map_nil, bufsf_ein, bufsf_xlen]; rfl

theorem wordOf_frame (W : List Bool) (n : ℕ) :
    Program.wordOf ((List.map Array.toList [(bitsToNats (frameBits W)).toArray]).zip
      (List.map (fun x => x.2) [(n, 1)])) = encodeTuple [W] := by
  show unchunk 1 (bitsToNats _) = _
  rw [unchunk_one_bitsToNats, encodeTuple_cons, encodeTuple_nil, List.append_nil]

/-- **The law of `enc`**, at any positive width `S`. -/
theorem run_enc (S κ : ℕ) (hS : 0 < S) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool) :
    (⟨explutCircuit S, "enc", κ⟩ : Program).run (encIn S κ mpk x μ) = encOutLaw S κ mpk x μ := by
  obtain ⟨a, halg, hin, hout, hbody⟩ := algorithm?_enc S
  have hw : Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) (encIn S κ mpk x μ) =
      [chunks (envG S κ "Ein") 1 (encIn S κ mpk x μ),
        [min (encIn S κ mpk x μ).length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"]] := by
    rw [hin, shapes_enc, wordIn_two]
  have hfit : (explutCircuit S).inputsFit κ a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) (encIn S κ mpk x μ)).map
        List.toArray) = true := by
    rw [hw, hin]
    simp only [Implementation.inputsFit, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, bufsf_ein, bufsf_xlen, Bool.and_true]
    simp only [List.size_toArray, length_chunks, Size.eval, beq_self_eq_true, Bool.true_and,
      List.length_singleton, decide_eq_true_eq]
    rw [Bool.and_eq_true]
    exact ⟨all_chunks _ _ _, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  have hrun := run_encBody κ S (Program.handler (ops := 0)) handler_coins_zero hS Tiles.program_split mpk x μ
  simp only [Program.run, Program.runWith, Program.runOracle, halg]
  rw [Implementation.run_of_algorithm? _ _ _ halg]
  simp only [List.length_map, guardM, hfit, ite_true, pure_bind]
  rw [show (explutCircuit S).sizeEnv κ = envG S κ from rfl, hbody, hout, hw, hin]
  have hinit : (explutCircuit S).initStore κ ["ein", "xlen"]
      (List.map List.toArray [chunks (envG S κ "Ein") 1 (encIn S κ mpk x μ),
        [min (encIn S κ mpk x μ).length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"]]) =
      encInit S κ (encIn S κ mpk x μ) := rfl
  simp only [List.length_cons, List.length_nil, decide_true, ite_true, LawfulFailure.pure_eq,
    pure_bind, hinit, hrun, shapes_eoutSim]
  simp only [Program.handler, OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, eval_coins', PMF.map_bind,
    PMF.pure_map]
  simp only [encOutLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun c0 => ?_)
  refine congrArg _ (funext fun c1 => ?_)
  refine congrArg _ (funext fun c2 => ?_)
  refine congrArg _ (funext fun c3 => ?_)
  refine congrArg _ (funext fun c4 => ?_)
  refine congrArg _ (funext fun c5 => ?_)
  refine congrArg _ (funext fun c6 => ?_)
  refine congrArg _ (funext fun c7 => ?_)
  refine congrArg PMF.pure ?_
  rw [wordOf_frame]
  rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun
