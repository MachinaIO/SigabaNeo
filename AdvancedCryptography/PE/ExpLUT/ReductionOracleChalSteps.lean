import PE.ExpLUT.ReductionOracleChalBufs

/-! # The challenge channel: the nodes of the own algorithm `chal`, one at a time -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Arch Cslib

theorem HB_coins_zero' : (HB.coins 0 : NB (List Bool)) = pure [] := by
  apply OptionT.ext
  simp [HB, SigabaNeo.Circuit.Ops.coins_zero, ProbComp.eval_pure, OptionT.lift]

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)

theorem updR_fr (F : String → List ℕ) (b : String) (ys : List ℕ) (h : ys.length = (F b).length) :
    updR kA env F (fr b) ys = Function.update F b ys := by
  simp [updR, fr, Index.eval, h]

theorem updAll_one (F : String → List ℕ) (r : Ref) (ys : List ℕ) :
    updAll kA env F [(r, ys)] = updR kA env F r ys := rfl

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

theorem toNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> simp

theorem st_eqw (F : String → List ℕ) (v u : ℕ) (hql : F "r.ql" = [v]) (hon : F "r.oneW" = [u])
    (hv : v < 2 ^ C.W) (hu : u < 2 ^ C.W) (hok : (F "r.ok").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨SigabaNeo.Circuit.Ops.EqW, tmEqW⟩
        [.const (C.oenv "Wq")] [fr "r.ql", fr "r.oneW"] [fr "r.ok"]) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ok" [(decide (v = u)).toNat]) ++ s.prefixed ap) := by
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl ?_ ?_ ?_ ?_]
  · simp [rdIns, SigabaNeo.Circuit.Ops.EqW, pt, Component.randAt, Component.env, HB_coins_zero', updAll, updR, hql, hon,
      fr, Index.eval, Size.eval, elem, port, hok, SigabaNeo.Circuit.Ops.elem, SigabaNeo.Circuit.Ops.pt,
      SigabaNeo.Circuit.Ops.port, SigabaNeo.Circuit.Ops.par,
      SigabaNeo.Circuit.Ports.tail_of_length_one hok]
  all_goals simp [rdIns, SigabaNeo.Circuit.Ops.EqW, pt, Component.randAt, Component.env, hql, hon,
      fr, Index.eval, Size.eval, hok, SigabaNeo.Circuit.Ops.elem, SigabaNeo.Circuit.Ops.pt,
      SigabaNeo.Circuit.Ops.port, SigabaNeo.Circuit.Ops.par, mem_ql, mem_oneW, mem_ok, ownW_ok,
      oenv_Wq, hv, hu, toNat_le_one]

/-- A bit gate of `PE.ExpLUT.ReductionOwn` (`And`, `AndNot`, `Or`) on own buffers. -/
theorem st_gate (component : Component) (tm : Impl component) (f : ℕ → ℕ → Bool) (x y z : String)
    (hin : component.inputs = [SigabaNeo.Circuit.Ops.pt "a" 1 1, SigabaNeo.Circuit.Ops.pt "b" 1 1])
    (hout : component.outputs = [SigabaNeo.Circuit.Ops.pt "c" 1 1])
    (hreq : ∀ ps xs, component.require ps xs = true) (hrand : component.randAt [] = 0)
    (hm : ∀ p q cs, component.meaning [] [[p], [q]] cs = [[(f p q).toNat]])
    (F : String → List ℕ) (p q : ℕ) (hx : F x = [p]) (hy : F y = [q]) (hp : p < 2) (hq : q < 2)
    (hz : (F z).length = 1) (mx : x ∈ ownNames C) (my : y ∈ ownNames C) (mz : z ∈ ownNames C)
    (wz : ownW C z = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨component, tm⟩ [] [fr x, fr y] [fr z]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F z [(f p q).toNat]) ++ s.prefixed ap) := by
  have hrd : rdIns kA env F ⟨component, tm⟩ [] [fr x, fr y] = [[p], [q]] := by
    simp [rdIns, hin, SigabaNeo.Circuit.Ops.pt, fr, Index.eval, Size.eval, hx, hy]
  rw [run_call_own C A kA a _ _ _ _ env F s (by simp [hin]) (by simp [hout]) ?_ ?_ ?_ ?_]
  · simp only [List.map_nil, hrand, HB_coins_zero', pure_bind, hrd, hm, List.zip_cons_cons,
      List.zip_nil_right, updAll_one]
    rw [updR_fr kA env F z _ (by simp [hz])]
  · simp [hin, SigabaNeo.Circuit.Ops.pt, fr, Index.eval, Size.eval, hx, hy, mx, my]
  · rw [hrd]; simp [hin, SigabaNeo.Circuit.Ops.pt, Size.eval]; omega
  · exact hreq _ _
  · intro cs; rw [hrd]; simp only [List.map_nil]; rw [hm]
    simp [fr, Index.eval, hz, mz, wz, toNat_lt_two, toNat_le_one]

theorem st_and (F : String → List ℕ) (p q : ℕ) (hx : F "r.ok" = [p]) (hy : F "r.sel" = [q])
    (hp : p < 2) (hq : q < 2) (hz : (F "r.tt").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨SigabaNeo.Circuit.Ops.And, tmAnd⟩ [] [fr "r.ok", fr "r.sel"]
        [fr "r.tt"]) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.tt" [(p != 0 && q != 0).toNat]) ++ s.prefixed ap) :=
  st_gate C A kA a env s _ _ (fun p q => (p != 0 && q != 0)) _ _ _ rfl rfl (fun _ _ => rfl) rfl
    (fun _ _ _ => rfl) F p q hx hy hp hq hz (mem_ok C) (mem_sel C) (mem_tt C) (ownW_tt C)

theorem st_andNot (F : String → List ℕ) (p q : ℕ) (hx : F "r.tt" = [p]) (hy : F "r.used" = [q])
    (hp : p < 2) (hq : q < 2) (hz : (F "r.go").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨SigabaNeo.Circuit.Ops.AndNot, tmAndNot⟩ []
        [fr "r.tt", fr "r.used"] [fr "r.go"]) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.go" [(p != 0 && !(q != 0)).toNat]) ++ s.prefixed ap) :=
  st_gate C A kA a env s _ _ (fun p q => (p != 0 && !(q != 0))) _ _ _ rfl rfl (fun _ _ => rfl) rfl
    (fun _ _ _ => rfl) F p q hx hy hp hq hz (mem_tt C) (mem_used C) (mem_go C) (ownW_go C)

theorem st_or (F : String → List ℕ) (p q : ℕ) (hx : F "r.used" = [p]) (hy : F "r.go" = [q])
    (hp : p < 2) (hq : q < 2) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨SigabaNeo.Circuit.Ops.Or, tmOr⟩ []
        [fr "r.used", fr "r.go"] [fr "r.used"]) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.used" [(p != 0 || q != 0).toNat]) ++ s.prefixed ap) :=
  st_gate C A kA a env s _ _ (fun p q => (p != 0 || q != 0)) _ _ _ rfl rfl (fun _ _ => rfl) rfl
    (fun _ _ _ => rfl) F p q hx hy hp hq (by simp [hx]) (mem_used C) (mem_go C) (mem_used C)
    (ownW_used C)

/-- The output of `EncBit⟨N, K⟩` on the bit `b0`. -/
def encAcc (N K b0 : ℕ) : List ℕ :=
  rcoefs N K (if b0 = 0 then 0 else algebraMap (ZMod (modQ K)) (RR N K) (2 ^ (K - 1)))

theorem length_encAcc (N K b0 : ℕ) : (encAcc N K b0).length = N := by simp [encAcc, rcoefs]

theorem lt_encAcc (N K b0 : ℕ) : ∀ y ∈ encAcc N K b0, y < 2 ^ K := by
  intro y hy
  simp only [encAcc, rcoefs, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem encbit_meaning (ps : List ℕ) (b0 : ℕ) (cs : List Bool) :
    EncBit.meaning ps [[b0]] cs = [encAcc (par ps 0) (par ps 1) b0] := rfl

theorem st_mu1 (F : String → List ℕ) (b0 : ℕ) (rest : List ℕ) (hq : F "r.q" = b0 :: rest)
    (hb : b0 < 2) (hmu : (F "r.mu1").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.copy (fr "r.mu1") (frc "r.q" 0) (.const 1)) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.mu1" [b0]) ++ s.prefixed ap) := by
  rw [run_copy_own C A kA a _ _ _ env F s (mem_q C) (by simp [frc, Index.eval, Size.eval, hq])
    (mem_mu1 C) (by simp [fr, Index.eval, Size.eval, hmu]) (by simp [fr, frc, Index.eval, Size.eval, hq, ownW_mu1, hb]; omega)]
  simp only [frc, Index.eval, Size.eval, hq, List.map_nil, List.sum_nil, add_zero, List.drop_zero,
    List.take_succ_cons, List.take_zero]
  rw [updR_fr kA env F _ _ (by simp [hmu])]

theorem st_encbit (F : String → List ℕ) (b0 : ℕ) (hmu : F "r.mu1" = [b0]) (hb : b0 < 2)
    (hacc : (F "r.acc").length = C.oenv "N") :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨EncBit, EncBit.tm⟩ [.const (C.oenv "N"), .const (C.oenv "K")]
        [fr "r.mu1"] [fr "r.acc"]) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.acc" (encAcc (C.oenv "N") (C.oenv "K") b0)) ++
        s.prefixed ap) := by
  have hrd : rdIns kA env F ⟨EncBit, EncBit.tm⟩ [.const (C.oenv "N"), .const (C.oenv "K")] [fr "r.mu1"] =
      [[b0]] := by
    simp [rdIns, EncBit, pt, fr, Index.eval, Size.eval, hmu]
  have hm : ∀ cs, EncBit.meaning ([.const (C.oenv "N"), .const (C.oenv "K")].map (Size.eval kA env))
      [[b0]] cs = [encAcc (C.oenv "N") (C.oenv "K") b0] := fun cs => by
    rw [encbit_meaning]; simp [par, Size.eval]
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl ?_ ?_ ?_ ?_]
  · rw [hrd]
    simp only [show (EncBit.randAt _ ) = 0 from rfl, HB_coins_zero', pure_bind]
    simp only [hm, List.zip_cons_cons, List.zip_nil_right, updAll_one]
    rw [updR_fr kA env F _ _ (by simp [length_encAcc, hacc])]
  · simp [EncBit, pt, fr, Index.eval, Size.eval, hmu, mem_mu1]
  · rw [hrd]; simp [EncBit, pt, Size.eval, hb]; omega
  · rfl
  · intro cs; rw [hrd, hm]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.length_singleton, true_and,
      List.mem_singleton, forall_eq, fr, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero]
    refine ⟨mem_acc C, by simp [length_encAcc, hacc], ?_⟩
    rw [ownW_acc]; exact lt_encAcc _ _ _

/-- `ys` written into `l` at offset `o`. -/
def spliceAt (l : List ℕ) (o : ℕ) (ys : List ℕ) : List ℕ := l.take o ++ ys ++ l.drop (o + ys.length)

/-- The output of `RAdd⟨1, N, K⟩`. -/
def addOut (N K : ℕ) (x y : List ℕ) : List ℕ := rcoefs N K (relem N K x + relem N K y)

/-- The output of `Unpack⟨n, w⟩`. -/
def unpackOut (n w : ℕ) (x : List ℕ) : List ℕ := fit (n * w) (bitsToNats (unchunk w x))

theorem length_addOut (N K : ℕ) (x y : List ℕ) : (addOut N K x y).length = N := by
  simp [addOut, rcoefs]

theorem lt_addOut (N K : ℕ) (x y : List ℕ) : ∀ v ∈ addOut N K x y, v < 2 ^ K := by
  intro v hv
  simp only [addOut, rcoefs, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem length_unpackOut (n w : ℕ) (x : List ℕ) : (unpackOut n w x).length = n * w := by
  simp [unpackOut, fit]

theorem lt_unpackOut (n w : ℕ) (x : List ℕ) : ∀ v ∈ unpackOut n w x, v < 2 := by
  intro v hv
  simp only [unpackOut, fit] at hv
  rcases List.mem_append.mp (List.mem_of_mem_take hv) with h | h
  · simp only [bitsToNats, List.mem_map] at h
    obtain ⟨b, -, rfl⟩ := h
    cases b <;> simp
  · rw [List.eq_of_mem_replicate h]; omega

theorem updR_zero (F : String → List ℕ) (b : String) (ys : List ℕ) :
    updR kA env F (fr b) ys = Function.update F b (spliceAt (F b) 0 ys) := by
  simp [updR, spliceAt, fr, Index.eval]

theorem radd_meaning (ps : List ℕ) (x y : List ℕ) (cs : List Bool) (hn : par ps 0 = 1) :
    RAdd.meaning ps [x, y] cs = [addOut (par ps 1) (par ps 2) x y] := by
  simp only [RAdd, hn, rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    relems, Nat.zero_mul, List.drop_zero, addOut, port, List.getD_cons_zero, List.getD_cons_succ]

theorem unpack_meaning (ps : List ℕ) (x : List ℕ) (cs : List Bool) :
    Unpack.meaning ps [x] cs = [unpackOut (par ps 0) (par ps 1) x] := rfl

theorem st_copyct (F : String → List ℕ) (hct : (F "r.ct").length = C.oenv "Cc" * C.oenv "N")
    (hct2 : (F "r.ct2").length = C.oenv "Cc" * C.oenv "N")
    (hw : ∀ y ∈ F "r.ct", y < 2 ^ C.oenv "K") :
    Node.run (rcircuit C A kA a) kA HB (.copy (frc "r.ct2" 0) (frc "r.ct" 0)
        (.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")))) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ct2" (F "r.ct")) ++ s.prefixed ap) := by
  rw [run_copy_own C A kA a _ _ _ env F s (mem_ct C) (by simp [frc, Index.eval, Size.eval, hct])
    (mem_ct2 C) (by simp [frc, Index.eval, Size.eval, hct2])
    (by
      intro y hy
      rw [show (frc "r.ct2" 0).buf = "r.ct2" from rfl, ownW_ct2]
      simp only [frc, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero, List.drop_zero] at hy
      exact hw y (List.mem_of_mem_take hy))]
  simp only [frc, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero, List.drop_zero]
  rw [← hct, List.take_length]
  have hd : (F "r.ct2").drop (F "r.ct").length = [] := List.drop_eq_nil_of_le (by omega)
  simp [updR, frc, Index.eval, Size.eval, hd]

theorem st_radd (F : String → List ℕ) (hct2 : (F "r.ct2").length = C.oenv "Cc" * C.oenv "N")
    (hacc : (F "r.acc").length = C.oenv "N")
    (hw2 : ∀ y ∈ F "r.ct2", y < 2 ^ C.oenv "K") (hwa : ∀ y ∈ F "r.acc", y < 2 ^ C.oenv "K") :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨RAdd, RAdd.tm⟩ [.const 1, .const (C.oenv "N"), .const (C.oenv "K")]
        [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }, fr "r.acc"]
        [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ct2" (spliceAt (F "r.ct2") (C.oenv "ccm" * C.oenv "N")
        (addOut (C.oenv "N") (C.oenv "K") (((F "r.ct2").drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N"))
          (F "r.acc")))) ++ s.prefixed ap) := by
  have hCc := oenv_Cc C
  have hle : C.oenv "ccm" * C.oenv "N" + C.oenv "N" ≤ (F "r.ct2").length := by
    rw [hct2, hCc]; ring_nf; omega
  have hrd : rdIns kA env F ⟨RAdd, RAdd.tm⟩ [.const 1, .const (C.oenv "N"), .const (C.oenv "K")]
      [{ buf := "r.ct2", idx := { base := .mul (.const (C.oenv "ccm")) (.const (C.oenv "N")) } }, fr "r.acc"] =
      [((F "r.ct2").drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N"), F "r.acc"] := by
    simp [rdIns, RAdd, pt, fr, Index.eval, Size.eval, Component.env, List.lookup,
      List.take_of_length_le (le_of_eq hacc)]
  have hm : ∀ cs, RAdd.meaning ([.const 1, .const (C.oenv "N"), .const (C.oenv "K")].map (Size.eval kA env))
      [((F "r.ct2").drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N"), F "r.acc"] cs =
      [addOut (C.oenv "N") (C.oenv "K") (((F "r.ct2").drop (C.oenv "ccm" * C.oenv "N")).take (C.oenv "N"))
          (F "r.acc")] := fun cs => by
    rw [radd_meaning _ _ _ _ (by simp [par, Size.eval])]; simp [par, Size.eval]
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl ?_ ?_ ?_ ?_]
  · rw [hrd]
    simp only [show (RAdd.randAt _ ) = 0 from rfl, HB_coins_zero', pure_bind]
    simp only [hm, List.zip_cons_cons, List.zip_nil_right, updAll_one]
    simp [updR, spliceAt, Index.eval, Size.eval]
  · simp [RAdd, pt, fr, Index.eval, Size.eval, Component.env, List.lookup, mem_ct2, mem_acc, hacc, hle]
  · rw [hrd]
    simp only [RAdd, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, Component.env, List.lookup]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simpa [Size.eval, Component.env, List.lookup] using hw2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · simpa [Size.eval, Component.env, List.lookup] using hwa x hx
  · rfl
  · intro cs; rw [hrd, hm]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.length_singleton, true_and,
      List.mem_singleton, forall_eq, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero]
    refine ⟨mem_ct2 C, by rw [length_addOut]; exact hle, ?_⟩
    rw [ownW_ct2]; exact lt_addOut _ _ _ _

theorem st_unpack (F : String → List ℕ) (hct2 : (F "r.ct2").length = C.oenv "Cc" * C.oenv "N")
    (hw2 : ∀ y ∈ F "r.ct2", y < 2 ^ C.oenv "K")
    (hans : C.oenv "Cc" * C.oenv "N" * C.oenv "K" ≤ (F "r.ans").length) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨Unpack, Unpack.tm⟩
        [.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")), .const (C.oenv "K")] [fr "r.ct2"] [fr "r.ans"]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.ans" (spliceAt (F "r.ans") 0
        (unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") (F "r.ct2")))) ++ s.prefixed ap) := by
  have hrd : rdIns kA env F ⟨Unpack, Unpack.tm⟩
      [.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")), .const (C.oenv "K")] [fr "r.ct2"] =
      [F "r.ct2"] := by
    simp [rdIns, Unpack, pt, fr, Index.eval, Size.eval, Component.env, List.lookup,
      List.take_of_length_le (le_of_eq hct2)]
  have hm : ∀ cs, Unpack.meaning ([.mul (.const (C.oenv "Cc")) (.const (C.oenv "N")), .const (C.oenv "K")].map
      (Size.eval kA env)) [F "r.ct2"] cs =
      [unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") (F "r.ct2")] := fun cs => by
    rw [unpack_meaning]; simp [par, Size.eval]
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl ?_ ?_ ?_ ?_]
  · rw [hrd]
    simp only [show (Unpack.randAt _ ) = 0 from rfl, HB_coins_zero', pure_bind]
    simp only [hm, List.zip_cons_cons, List.zip_nil_right, updAll_one]
    rw [updR_zero]
  · simp [Unpack, pt, fr, Index.eval, Size.eval, Component.env, List.lookup, mem_ct2, hct2]
  · rw [hrd]
    simp only [Unpack, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq,
      Size.eval, Component.env, List.lookup]
    intro x hx
    simpa [Size.eval, Component.env, List.lookup] using hw2 x hx
  · rfl
  · intro cs; rw [hrd, hm]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.length_singleton, true_and,
      List.mem_singleton, forall_eq, fr, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero]
    refine ⟨mem_ans C, by rw [length_unpackOut]; omega, ?_⟩
    rw [ownW_ans]; exact lt_unpackOut _ _ _

theorem st_select (F : String → List ℕ) (g c z : ℕ) (hg : F "r.go" = [g]) (hc : F "r.Cn" = [c])
    (hz : F "r.zw" = [z]) (hcw : c < 2 ^ C.W) (hzw : z < 2 ^ C.W) (hal : (F "r.al").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.select (fr "r.al") (fr "r.go") (fr "r.Cn") (fr "r.zw")) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.al" [if g ≠ 0 then c else z]) ++ s.prefixed ap) := by
  obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp hal
  simp only [Node.run]
  rw [readRef_Eg C kA F _ env _ _ (mem_go C) (by simp [fr, Index.eval, hg]), pure_bind]
  simp only [fr, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero, List.drop_zero, hg,
    List.take_succ_cons, List.take_zero, List.headD_cons]
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0
    simp only [ne_eq, not_true_eq_false, ite_false]
    rw [readRef_Eg C kA F _ env _ _ (mem_zw C) (by simp [Index.eval, hz]), pure_bind]
    simp only [fr, Index.eval, List.map_nil, List.sum_nil, add_zero, sev0, List.drop_zero, hz,
      List.take_succ_cons, List.take_zero]
    rw [writeRef_rg C A kA a kA F s env _ _ (mem_al C) (by simp [Index.eval, hal])
      (by simp [ownW_al, hzw])]
    congr 2; simp [updR, Index.eval, hx0]
  · simp only [ne_eq, Nat.pos_iff_ne_zero.mp h0, not_false_eq_true, ite_true]
    rw [readRef_Eg C kA F _ env _ _ (mem_Cn C) (by simp [Index.eval, hc]), pure_bind]
    simp only [fr, Index.eval, List.map_nil, List.sum_nil, add_zero, sev0, List.drop_zero, hc,
      List.take_succ_cons, List.take_zero]
    rw [writeRef_rg C A kA a kA F s env _ _ (mem_al C) (by simp [Index.eval, hal])
      (by simp [ownW_al, hcw])]
    congr 2; simp [updR, Index.eval, hx0]

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal
