import PE.ExpLUT.ReductionOracleKeyChHead

/-!
# The key channel: the run of `key`

`nfNB`: the computations of `NB` without failure; a computation `Run.Good nfNB Q` has only outcomes
`some v` with `Q v` (`good_support`). `key_body`: the run of `ownNode C "key"` from contents `F`
with the query word `w` never fails and ends with contents `G` that agree with `F` off the buffers
the body writes, fit the buffers, and hold in `al` the constant `Kn` or `zw` by the validity bit.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch

theorem optionT_lift_pure_pmf {α : Type} (a : α) :
    (OptionT.lift (PMF.pure a) : NB α) = pure a := by
  apply OptionT.ext
  simp [OptionT.run_lift]

theorem optionT_lift_bind_pmf {α β : Type} (z : PMF α) (w : α → PMF β) :
    (OptionT.lift z >>= fun a => OptionT.lift (w a) : NB β) = OptionT.lift (z >>= w) := by
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_lift, Option.elimM, PMF.bind_bind, PMF.pure_bind, Option.elim]

/-- The computations of `NB` that never fail. -/
def nfNB : NoFail NB where
  P x := ∃ z, x = OptionT.lift z
  pure' a := ⟨PMF.pure a, (optionT_lift_pure_pmf a).symm⟩
  bind' x f := by
    rintro ⟨z, rfl⟩ hf
    choose w hw using hf
    refine ⟨z >>= w, ?_⟩
    rw [← optionT_lift_bind_pmf]
    congr 1
    funext a
    exact hw a

theorem nfNB_coins (n : ℕ) : nfNB.P (HB.coins n) := ⟨_, rfl⟩

theorem good_support {α : Type} {Q : α → Prop} {x : NB α} (h : Run.Good nfNB Q x) :
    ∀ o ∈ x.run.support, ∃ v, o = some v ∧ Q v := by
  obtain ⟨y, ⟨z, rfl⟩, rfl⟩ := h
  intro o ho
  simp [OptionT.run_map, OptionT.run_lift, PMF.support_map, PMF.support_bind] at ho
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := ho
  exact ⟨a, rfl, ha⟩

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- The buffers the run of `key` may write. -/
def kW : List String :=
  ["r.vok", "r.tab", "r.mode", "r.zst", "r.ust", "r.out"] ++ writesAll (keyMid C) ++ ["r.al"]

theorem keyMid_not_written : ∀ c ∈ ["r.vok", "r.Kn", "r.zw"], c ∉ writesAll (keyMid C) := by
  simp only [keyMid, writesAll, writes, List.append_nil, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]
  decide

/-- **The run of `key`**: it does not fail, and ends in contents that fit, agree with `F` off
`kW`, and hold in `al` the constant `Kn` or `zw` by the validity bit. -/
theorem run_key (env : String → ℕ) (F : String → List ℕ) (hF : KFits C F) (w : List Bool)
    (hw : w.length ≤ C.L) (hL : C.L < 2 ^ C.W) (hq : F "r.q" = fit C.L (bitsToNats w))
    (hql : F "r.ql" = [w.length % 2 ^ C.W]) (sv : ℕ) (hsel : F "r.sel" = [sv]) :
    Run.Good nfNB (fun s' => ∃ G, s' = Eg C G ++ s.prefixed ap ∧ KFits C G ∧
        (∀ c, c ∉ kW C → G c = F c) ∧
        G "r.al" = if vokV (tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w)
          (decide (bpStates (C.oenv "S") (C.oenv "b")
            ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb")
            (C.oenv "kk") ≠ 0)).toNat sv ≠ 0 then F "r.Kn" else F "r.zw")
      (Node.run (rcircuit C A kA a) kA HB (ownNode C "key") env (Eg C F ++ s.prefixed ap)) := by
  obtain ⟨G1, e1, f1, k1, v1⟩ := run_keyHead C A kA a s env F hF w hw hL hq hql sv hsel
  rw [ownNode_key, Node.run_seq, Node.runAll_append, Node.runAll_append, e1, pure_bind]
  have hm := keyMid_not_written C
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨m1, m2, m3⟩ := hm
  refine good_bind nfNB (safe_runAll_own C A kA a s nfNB nfNB_coins (keyMid C) env G1
    (safe_keyMid C kA env) f1) fun s2 h2 => ?_
  obtain ⟨G2, rfl, f2, k2⟩ := h2
  obtain ⟨G3, e3, f3, k3, v3⟩ := run_keyEnd C A kA a s env G2 f2 _ ((k2 _ m1).trans v1)
  rw [e3]
  refine good_pure nfNB ⟨G3, rfl, f3, fun c hc => ?_, ?_⟩
  · simp only [kW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    rw [k3 c hc3, k2 c hc2, k1 c (by simpa using hc1)]
  · rw [v3, k2 _ m2, k2 _ m3, k1 _ (by decide), k1 _ (by decide)]

end AdvancedCryptography.ExpLUT.Red.Oracle

end
