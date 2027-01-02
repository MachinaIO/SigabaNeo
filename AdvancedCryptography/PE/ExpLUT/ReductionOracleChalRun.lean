import PE.ExpLUT.ReductionOracleChalSteps

/-! # The challenge channel: the run of the own algorithm `chal` -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Arch Cslib

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)

/-- The body of the own algorithm `chal`. -/
def chalBody : Node := .seq [
  .call ⟨SigabaNeo.Circuit.Ops.EqW, Ops.EqW.tm⟩ [.const (C.oenv "Wq")] [fr "r.ql", fr "r.oneW"] [fr "r.ok"],
  .copy (fr "r.mu1") (frc "r.q" 0) (.const 1),
  .call ⟨EncBit, EncBit.tm⟩ [.const (C.oenv "N"), .const (C.oenv "K")] [fr "r.mu1"] [fr "r.acc"],
  .copy (frc "r.ct2" 0) (frc "r.ct" 0) (.mul (.const (C.oenv "Cc")) (.const (C.oenv "N"))),
  .call ⟨RAdd, RAdd.tm⟩ [.const 1, .const (C.oenv "N"), .const (C.oenv "K")]
    [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }, fr "r.acc"]
    [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }],
  .call ⟨Unpack, Unpack.payloadTM⟩ [.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")), .const (C.oenv "K")]
    [fr "r.ct2"] [fr "r.ans"],
  .call ⟨SigabaNeo.Circuit.Ops.And, Ops.And.tm⟩ [] [fr "r.ok", fr "r.sel"] [fr "r.tt"],
  .call ⟨SigabaNeo.Circuit.Ops.AndNot, Ops.AndNot.tm⟩ [] [fr "r.tt", fr "r.used"] [fr "r.go"],
  .call ⟨SigabaNeo.Circuit.Ops.Or, Ops.Or.tm⟩ [] [fr "r.used", fr "r.go"] [fr "r.used"],
  .select (fr "r.al") (fr "r.go") (fr "r.Cn") (fr "r.zw")]

theorem ownNode_chal : ownNode C (chanAlg (2 : Fin 3).val) = chalBody C := rfl

/-- The challenge register after `RAdd`: the ciphertext with the encoded bit added to the last
ring element. -/
def ct2Of (ct : List ℕ) (b0 : ℕ) : List ℕ :=
  spliceAt ct (C.oenv "ccm" * C.oenv "N") (addOut (C.oenv "N") (C.oenv "K")
    ((ct.drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N")) (encAcc (C.oenv "N") (C.oenv "K") b0))

/-- The go bit of `chal`. -/
def goOf (v u s0 u0 : ℕ) : ℕ :=
  (((decide (v = u)).toNat != 0 && s0 != 0).toNat != 0 && !(u0 != 0)).toNat

/-- The contents after the body of `chal`. -/
def chalF (F : String → List ℕ) (b0 v u s0 u0 c : ℕ) : String → List ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update F
    "r.ok" [(decide (v = u)).toNat]) "r.mu1" [b0])
    "r.acc" (encAcc (C.oenv "N") (C.oenv "K") b0))
    "r.ct2" (F "r.ct"))
    "r.ct2" (ct2Of C (F "r.ct") b0))
    "r.ans" (spliceAt (F "r.ans") 0 (unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K")
      (ct2Of C (F "r.ct") b0))))
    "r.tt" [((decide (v = u)).toNat != 0 && s0 != 0).toNat])
    "r.go" [goOf v u s0 u0])
    "r.used" [(u0 != 0 || goOf v u s0 u0 != 0).toNat])
    "r.al" [if goOf v u s0 u0 ≠ 0 then c else 0]

theorem st_copyct' (F : String → List ℕ) (X : List ℕ) (hX : F "r.ct" = X)
    (hct : X.length = C.oenv "Cc" * C.oenv "N")
    (hct2 : (F "r.ct2").length = C.oenv "Cc" * C.oenv "N")
    (hw : ∀ y ∈ X, y < 2 ^ C.oenv "K") :
    Node.run (rcircuit C A kA a) kA HB (.copy (frc "r.ct2" 0) (frc "r.ct" 0)
        (.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")))) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ct2" X) ++ s.prefixed ap) := by
  subst hX; exact st_copyct C A kA a env s F hct hct2 hw

theorem st_radd' (F : String → List ℕ) (X Y : List ℕ) (hX : F "r.ct2" = X) (hY : F "r.acc" = Y)
    (hct2 : X.length = C.oenv "Cc" * C.oenv "N") (hacc : Y.length = C.oenv "N")
    (hw2 : ∀ y ∈ X, y < 2 ^ C.oenv "K") (hwa : ∀ y ∈ Y, y < 2 ^ C.oenv "K") :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨RAdd, RAdd.tm⟩ [.const 1, .const (C.oenv "N"), .const (C.oenv "K")]
        [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }, fr "r.acc"]
        [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ct2" (spliceAt X (C.oenv "ccm" * C.oenv "N")
        (addOut (C.oenv "N") (C.oenv "K") ((X.drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N"))
          Y))) ++ s.prefixed ap) := by
  subst hX hY; exact st_radd C A kA a env s F hct2 hacc hw2 hwa

theorem st_unpack' (F : String → List ℕ) (X A0 : List ℕ) (hX : F "r.ct2" = X) (hA : F "r.ans" = A0)
    (hct2 : X.length = C.oenv "Cc" * C.oenv "N")
    (hw2 : ∀ y ∈ X, y < 2 ^ C.oenv "K")
    (hans : C.oenv "Cc" * C.oenv "N" * C.oenv "K" ≤ A0.length) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨Unpack, Unpack.payloadTM⟩
        [.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")), .const (C.oenv "K")] [fr "r.ct2"] [fr "r.ans"]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ans" (spliceAt A0 0
        (unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") X))) ++ s.prefixed ap) := by
  subst hX hA; exact st_unpack C A kA a env s F hct2 hw2 hans

theorem lt_spliceAt {l ys : List ℕ} {o B : ℕ} (hl : ∀ y ∈ l, y < B) (hy : ∀ y ∈ ys, y < B) :
    ∀ y ∈ spliceAt l o ys, y < B := by
  intro y h
  simp only [spliceAt, List.mem_append] at h
  rcases h with (h | h) | h
  · exact hl y (List.mem_of_mem_take h)
  · exact hy y h
  · exact hl y (List.mem_of_mem_drop h)

theorem length_spliceAt {l ys : List ℕ} {o : ℕ} (h : o + ys.length ≤ l.length) :
    (spliceAt l o ys).length = l.length := by
  simp only [spliceAt, List.length_append, List.length_take, List.length_drop]; omega

theorem length_ct2Of (ct : List ℕ) (b0 : ℕ) (h : ct.length = C.oenv "Cc" * C.oenv "N") :
    (ct2Of C ct b0).length = C.oenv "Cc" * C.oenv "N" := by
  rw [ct2Of, length_spliceAt (by rw [length_addOut, h, oenv_Cc]; ring_nf; omega), h]

theorem lt_ct2Of (ct : List ℕ) (b0 : ℕ) (h : ∀ y ∈ ct, y < 2 ^ C.oenv "K") :
    ∀ y ∈ ct2Of C ct b0, y < 2 ^ C.oenv "K" :=
  lt_spliceAt h (lt_addOut _ _ _ _)

/-- **The body of `chal`** on own buffers. -/
theorem run_chal (F : String → List ℕ) (b0 : ℕ) (rest : List ℕ) (v u s0 u0 c : ℕ)
    (hq : F "r.q" = b0 :: rest) (hb0 : b0 < 2)
    (hql : F "r.ql" = [v]) (hv : v < 2 ^ C.W) (hon : F "r.oneW" = [u]) (hu : u < 2 ^ C.W)
    (hok : (F "r.ok").length = 1) (hmu : (F "r.mu1").length = 1)
    (hacc : (F "r.acc").length = C.oenv "N")
    (hct : (F "r.ct").length = C.oenv "Cc" * C.oenv "N") (hctw : ∀ y ∈ F "r.ct", y < 2 ^ C.oenv "K")
    (hct2 : (F "r.ct2").length = C.oenv "Cc" * C.oenv "N")
    (hans : C.oenv "Cc" * C.oenv "N" * C.oenv "K" ≤ (F "r.ans").length)
    (hsel : F "r.sel" = [s0]) (hs0 : s0 < 2) (htt : (F "r.tt").length = 1)
    (hused : F "r.used" = [u0]) (hu0 : u0 < 2) (hgo : (F "r.go").length = 1)
    (hCn : F "r.Cn" = [c]) (hc : c < 2 ^ C.W) (hzw : F "r.zw" = [0]) (hal : (F "r.al").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (chalBody C) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (chalF C F b0 v u s0 u0 c) ++ s.prefixed ap) := by
  simp only [chalBody, Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  rw [st_eqw C A kA a env s F v u hql hon hv hu hok, pure_bind]
  rw [st_mu1 C A kA a env s _ b0 rest (by simp [Function.update_apply, hq]) hb0
    (by simp [Function.update_apply, hmu]), pure_bind]
  rw [st_encbit C A kA a env s _ b0 (by simp [Function.update_apply]) hb0
    (by simp [Function.update_apply, hacc]), pure_bind]
  rw [st_copyct' C A kA a env s _ (F "r.ct") (by simp [Function.update_apply]) hct
    (by simp [Function.update_apply, hct2]) hctw, pure_bind]
  rw [st_radd' C A kA a env s _ (F "r.ct") (encAcc (C.oenv "N") (C.oenv "K") b0)
    (by simp [Function.update_apply]) (by simp [Function.update_apply]) hct (length_encAcc _ _ _)
    hctw (lt_encAcc _ _ _), pure_bind]
  rw [st_unpack' C A kA a env s _ (ct2Of C (F "r.ct") b0) (F "r.ans")
    (by simp [Function.update_apply, ct2Of]) (by simp [Function.update_apply])
    (length_ct2Of C _ b0 hct) (lt_ct2Of C _ b0 hctw) hans, pure_bind]
  rw [st_and C A kA a env s _ (decide (v = u)).toNat s0 (by simp [Function.update_apply]) (by simp [Function.update_apply, hsel])
    (toNat_lt_two _) hs0 (by simp [Function.update_apply, htt]), pure_bind]
  rw [st_andNot C A kA a env s _ ((decide (v = u)).toNat != 0 && s0 != 0).toNat u0 (by simp [Function.update_apply])
    (by simp [Function.update_apply, hused]) (toNat_lt_two _) hu0 (by simp [Function.update_apply, hgo]),
    pure_bind]
  rw [st_or C A kA a env s _ u0 (goOf v u s0 u0) (by simp [Function.update_apply, hused])
    (by simp [Function.update_apply, goOf]) hu0 (toNat_lt_two _), pure_bind]
  rw [st_select C A kA a env s _ (goOf v u s0 u0) c 0 (by simp [Function.update_apply, goOf])
    (by simp [Function.update_apply, hCn]) (by simp [Function.update_apply, hzw]) hc
    (Nat.two_pow_pos _) (by simp [Function.update_apply, hal]), pure_bind]
  rfl

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal
