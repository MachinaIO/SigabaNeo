import PE.ExpLUT.ReductionSetupRun

/-!
# The setup of the attribute-hiding reduction: the own part

`run_head`: `init`, the constant `1` in `r.one1`, the input length in `r.inl` and the input bits
in `r.in` turn the initial own buffers into those of the encoding `E` of the initial state
(`fE C inst 0`, the length `il = 0` not yet written).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Dim Arch
open SigabaNeo.Circuit.Ports (byName setAt)

namespace Stp

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- The own buffers of the encoding of the initial state, with `il` in `r.il`. -/
def fE (inst : Bridge.CInst C.D) (il : ℕ) : String → Array ℕ := fun x =>
  match ownVal C inst il {} x with
  | some v => v.toArray
  | none => Array.replicate (ownLen C x) 0

variable (env : String → ℕ) (Z : Store)

set_option maxRecDepth 100000

theorem run_const1 (x : String) (hx : x ∈ ownNames) (w c : ℕ) (f : String → Array ℕ)
    (h1 : (f x).size = 1) (hw : c % 2 ^ w < 2 ^ ownWidth C x) :
    Node.run (rcircuit C A kA a) kA HB (.call oConst [.const w, .const c] [] [fr x]) env (own C f Z) =
      pure (own C (Function.update f x #[c % 2 ^ w]) Z) := by
  rw [run_const_own C A kA a f Z env w c (fr x) hx (by simp [fr, Index.eval, Size.eval, h1]) hw]
  obtain ⟨y, hy⟩ : ∃ y, (f x).toList = [y] :=
    List.length_eq_one_iff.mp (by simpa using h1)
  have : setAt (f x) ((fr x).idx.eval kA env) [c % 2 ^ w] = #[c % 2 ^ w] := by
    apply Array.ext'
    simp [setAt, fr, Index.eval, Size.eval, hy]
  simp only [show (fr x).buf = x from rfl]
  rw [this]

theorem setAt_mid (P R Q : List ℕ) (v : ℕ) :
    setAt (P ++ 0 :: R ++ Q).toArray P.length [v] = (P ++ v :: R ++ Q).toArray := by
  apply Array.ext'
  simp [setAt, List.drop_append, List.take_append]

theorem run_bits (l : List Bool) : ∀ (k : ℕ) (P Q : List ℕ) (f : String → Array ℕ),
    P.length = k → f "r.in" = (P ++ List.replicate l.length 0 ++ Q).toArray →
    Node.runAll (rcircuit C A kA a) kA HB ((l.zipIdx k).filterMap fun (b, i) =>
        if b then some (.call oConst [cs 1, cs 1] [] [frc "r.in" i]) else none) env (own C f Z) =
      pure (own C (Function.update f "r.in" (P ++ bitsToNats l ++ Q).toArray) Z) := by
  induction l with
  | nil =>
    intro k P Q f _ hf
    simp only [List.zipIdx_nil, List.filterMap_nil, Node.runAll_nil, bitsToNats, List.map_nil,
      List.append_nil]
    rw [← show f "r.in" = (P ++ Q).toArray by simpa using hf, Function.update_eq_self]
  | cons b l ih =>
    intro k P Q f hk hf
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih (k + 1) (P ++ [0]) Q f (by simp [hk]) (by rw [hf]; simp [List.replicate_succ])]
      simp [bitsToNats]
    | true =>
      subst hk
      simp only [ite_true, Node.runAll_cons]
      have hsz : (f "r.in").size = P.length + 1 + l.length + Q.length := by
        rw [hf]; simp; omega
      have e : (frc "r.in" P.length).idx.eval kA env = P.length := by
        simp [frc, Index.eval, Size.eval]
      have eb : (frc "r.in" P.length).buf = "r.in" := rfl
      rw [run_const_own C A kA a f Z env 1 1 (frc "r.in" P.length)
        (show "r.in" ∈ ownNames by decide) (by rw [e, eb, hsz]; omega)
        (by rw [eb, wid_in]; decide), e, eb, pure_bind, hf, List.length_cons,
        show P ++ List.replicate (l.length + 1) 0 ++ Q = P ++ 0 :: List.replicate l.length 0 ++ Q by
          simp [List.replicate_succ], setAt_mid, show 1 % 2 ^ 1 = 1 from rfl,
        ih (P.length + 1) (P ++ [1]) Q _ (by simp) (by simp), Function.update_idem]
      simp [bitsToNats]

theorem run_inputBits (f : String → Array ℕ)
    (hf : f "r.in" = Array.replicate C.inpLen 0) :
    Node.runAll (rcircuit C A kA a) kA HB (inputBits C) env (own C f Z) =
      pure (own C (Function.update f "r.in" (bitsToNats C.inp).toArray) Z) := by
  have := run_bits C A kA a env Z C.inp 0 [] [] f rfl (by rw [hf]; simp [Consts.inpLen])
  simpa [inputBits] using this

@[simp] theorem fr_buf (x : String) : (fr x).buf = x := rfl

theorem ic_eq (inst : Bridge.CInst C.D) : ic C inst = [(ic C inst).getD 0 [], (ic C inst).getD 1 [],
    (ic C inst).getD 2 [], (ic C inst).getD 3 [], (ic C inst).getD 4 [], (ic C inst).getD 5 []] := by
  simp [ic, instCoefs]

/-- The own buffers after `init`, `r.one1`, `r.inl` and `r.in`. -/
def fH (inst : Bridge.CInst C.D) : String → Array ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (f0 C inst)
    "r.iaB" ((ic C inst).getD 0 []).toArray) "r.ivB" ((ic C inst).getD 1 []).toArray)
    "r.iad" ((ic C inst).getD 2 []).toArray) "r.ivd" ((ic C inst).getD 3 []).toArray)
    "r.iaH" ((ic C inst).getD 4 []).toArray) "r.ivH" ((ic C inst).getD 5 []).toArray)
    "r.one" (coefsOf C.D 1).toArray) "r.e10" (coefsL C [1, 0]).toArray)
    "r.e01" (coefsL C [0, 1]).toArray) "r.g0" (gRowD C.D 0).toArray)
    "r.g1" (gRowD C.D 1).toArray) "r.Mn" #[C.oenv "Lmpk" % 2 ^ C.oenv "Wq"])
    "r.Cn" #[C.oenv "Lct" % 2 ^ C.oenv "Wq"]) "r.Kn" #[C.oenv "Lsk" % 2 ^ C.oenv "Wq"])
    "r.oneW" #[1 % 2 ^ C.oenv "Wq"]) "r.one1" #[1 % 2 ^ 1]) "r.inl" #[C.inpLen % 2 ^ C.W])
    "r.in" (bitsToNats C.inp).toArray

theorem run_headH (inst : Bridge.CInst C.D) (hNx : (iw C inst).length ≤ C.Nx)
    (hW : C.Nx < 2 ^ C.W) :
    Node.runAll (rcircuit C A kA a) kA HB ([ownNode C "init",
        .call oConst [cs 1, cs 1] [] [fr "r.one1"],
        .call oConst [cs C.W, cs C.inpLen] [] [fr "r.inl"]] ++ inputBits C) env
        (own C (f0 C inst) Z) = pure (own C (fH C inst) Z) := by
  have z : ∀ x, x ≠ "r.x" → x ≠ "r.xl" → f0 C inst x = Array.replicate (ownLen C x) 0 :=
    fun x h1 h2 => by simp [f0, h1, h2]
  rw [Node.runAll_append, ownNode_init, initNode]
  simp only [Node.runAll_cons, Node.runAll_nil, Node.run_seq]
  rw [run_parse C A kA a inst hNx hW Z env, pure_bind, ic_eq]
  simp only [writes, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fr_buf]
  rw [run_mono C A kA a env Z _ (by simp [Function.update_apply, z, len_one])
    (by simp [Function.update_apply, z, len_zbit]), pure_bind]
  rw [run_e10 C A kA a env Z _ (by simp) (by simp [Function.update_apply, z]), pure_bind]
  rw [run_e01 C A kA a env Z _ (by simp [Function.update_apply]) (by simp [Function.update_apply, z]),
    pure_bind]
  rw [run_scaleG C A kA a env Z "r.e10" "r.g0" (by decide) (by decide) 0 [1, 0]
    (by intro r hr; interval_cases r <;> simp) rfl _ (by simp [Function.update_apply, z])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, coefsL]) (len_g0 C)
    (wid_g0 C), pure_bind]
  rw [run_scaleG C A kA a env Z "r.e01" "r.g1" (by decide) (by decide) 1 [0, 1]
    (by intro r hr; interval_cases r <;> simp) rfl _ (by simp [Function.update_apply, z])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, coefsL]) (len_g1 C)
    (wid_g1 C), pure_bind]
  rw [run_const1 C A kA a env Z "r.Mn" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_Mn]) (by rw [wid_Mn]; exact Nat.mod_lt _ (by positivity)),
    pure_bind]
  rw [run_const1 C A kA a env Z "r.Cn" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_Cn]) (by rw [wid_Cn]; exact Nat.mod_lt _ (by positivity)),
    pure_bind]
  rw [run_const1 C A kA a env Z "r.Kn" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_Kn]) (by rw [wid_Kn]; exact Nat.mod_lt _ (by positivity)),
    pure_bind]
  rw [show (1 : Size) = .const 1 from rfl]
  rw [run_const1 C A kA a env Z "r.oneW" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_oneW])
    (by rw [wid_oneW]; exact Nat.mod_lt _ (by positivity))]
  simp only [pure_bind, bind_pure]
  rw [run_const1 C A kA a env Z "r.one1" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_one1])
    (by rw [wid_one1]; exact Nat.mod_lt _ (by positivity)), pure_bind]
  rw [run_const1 C A kA a env Z "r.inl" (by decide) _ _ _
    (by simp [Function.update_apply, z, len_inl])
    (by rw [wid_inl]; exact Nat.mod_lt _ (by positivity)), pure_bind]
  rw [run_inputBits C A kA a env Z _ (by simp [Function.update_apply, z, len_in])]
  rfl

theorem fE_0 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 0 []).toArray = fE C inst 0 "r.iaB" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_1 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 1 []).toArray = fE C inst 0 "r.ivB" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_2 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 2 []).toArray = fE C inst 0 "r.iad" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_3 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 3 []).toArray = fE C inst 0 "r.ivd" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_4 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 4 []).toArray = fE C inst 0 "r.iaH" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_5 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    ((ic C inst).getD 5 []).toArray = fE C inst 0 "r.ivH" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_6 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (coefsOf C.D 1).toArray = fE C inst 0 "r.one" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_7 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (coefsL C [1, 0]).toArray = fE C inst 0 "r.e10" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_8 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (coefsL C [0, 1]).toArray = fE C inst 0 "r.e01" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_9 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (gRowD C.D 0).toArray = fE C inst 0 "r.g0" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_10 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (gRowD C.D 1).toArray = fE C inst 0 "r.g1" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_11 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[C.oenv "Lmpk" % 2 ^ C.oenv "Wq"] = fE C inst 0 "r.Mn" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_12 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[C.oenv "Lct" % 2 ^ C.oenv "Wq"] = fE C inst 0 "r.Cn" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_13 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[C.oenv "Lsk" % 2 ^ C.oenv "Wq"] = fE C inst 0 "r.Kn" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_14 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[1 % 2 ^ C.oenv "Wq"] = fE C inst 0 "r.oneW" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_15 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[1 % 2 ^ 1] = fE C inst 0 "r.one1" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_16 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    #[C.inpLen % 2 ^ C.W] = fE C inst 0 "r.inl" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

theorem fE_17 (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) :
    (bitsToNats C.inp).toArray = fE C inst 0 "r.in" := by
  simp [fE, ownVal, gRow_eq, Consts.Lmpk, Consts.Lct, Consts.Lsk, Consts.oenv_Wq, Nat.mod_eq_of_lt hin]

/-- The own buffers the head of the setup writes. -/
def headNames : List String := ["r.iaB", "r.ivB", "r.iad", "r.ivd", "r.iaH", "r.ivH", "r.one", "r.e10", "r.e01", "r.g0", "r.g1", "r.Mn", "r.Cn", "r.Kn", "r.oneW", "r.one1", "r.inl", "r.in"]

theorem update_foldl' (f g : String → Array ℕ) (l : List String) (h : ∀ x, x ∉ l → f x = g x) :
    l.foldl (fun h a => Function.update h a (g a)) f = g := by
  induction l generalizing f with
  | nil => funext x; exact h x (by simp)
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [Function.update_of_ne hxa]
      exact h x (by simp [hxa, hx])

theorem f0_default (inst : Bridge.CInst C.D) (x : String) (hx : x ∉ headNames) :
    f0 C inst x = fE C inst 0 x := by
  simp only [headNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  simp only [fE, ownVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, ite_false]
  unfold f0
  split_ifs <;> subst_vars <;> first
    | rfl
    | simp [redInputs]
    | simp [len_sel, len_used, len_il]

theorem fH_eq (inst : Bridge.CInst C.D) (hin : C.inpLen < 2 ^ C.W) : fH C inst = fE C inst 0 := by
  unfold fH
  rw [fE_0 C inst hin, fE_1 C inst hin, fE_2 C inst hin, fE_3 C inst hin, fE_4 C inst hin, fE_5 C inst hin, fE_6 C inst hin, fE_7 C inst hin, fE_8 C inst hin, fE_9 C inst hin, fE_10 C inst hin, fE_11 C inst hin, fE_12 C inst hin, fE_13 C inst hin, fE_14 C inst hin, fE_15 C inst hin, fE_16 C inst hin, fE_17 C inst hin]
  exact update_foldl' (f0 C inst) (fE C inst 0) headNames (f0_default C inst)

end Stp

end AdvancedCryptography.ExpLUT.Red

end
