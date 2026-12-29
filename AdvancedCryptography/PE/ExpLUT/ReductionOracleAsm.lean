import PE.ExpLUT.ReductionOracleTail
import PE.ExpLUT.ReductionOracleSides
import PE.ExpLUT.ReductionOwnPfx

/-!
# The replaced oracle nodes: assembly

`oracleGoal_of`: `OracleGoal` from the behaviour of the three channels (`ChanOK`). The replaced
node reads the query as the adversary's node does (`run_readQuery`), runs the own algorithm of
the channel and `clear1` (`ChanOK`, in the environment read through the prefix `opre A` of the
own loop variables, `Body.run_ownPart`), and writes the answer and clears as the adversary's node
writes it (`run_ansTail`); an oracle name that is not a channel fails on both sides.
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false
set_option linter.deprecated false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Dim
open SigabaNeo.Circuit.Ports (WR shOut mem_support_mapM_rdA wordOf_le qBound)

theorem run_bind_pure' {α β : Type} (x : NB α) (g : α → β) :
    (x >>= fun a => pure (g a)).run = x.run.map (Option.map g) := by
  rw [SigabaNeo.Circuit.Ports.runB_bind, PMF.map]
  congr 1; funext o; cases o <;> rfl

theorem fE_q (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.q" = List.replicate C.L 0 := by
  rw [← ownL_q C]; simp [fE, ownVal]

theorem fE_ql (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.ql" = [0] := by
  have : fE C inst il st "r.ql" = List.replicate (ownL C "r.ql") 0 := by simp [fE, ownVal]
  rw [this, ownL_ql]; rfl

/-- The reduction's side of a channel. -/
theorem run_B_ch (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (o : String) (i : ℕ) (hi : i < 3)
    (ho : o.toNat? = some i) (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run (rcircuit C A kA a) kA HB (handle C (opre A) o (pre A ins) (pre A outs)) env
        (encS C inst il st s) =
      ins.mapM (rdA A kA env s) >>= fun xs =>
        Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C (chanAlg i), clear1 C])
          (penv (opre A) env) (Eg C (qk C (fE C inst il st) (Program.wordOf xs)) ++ s.prefixed ap) >>= fun s3 =>
            (Node.run (rcircuit C A kA a) kA HB
              (writeAnswer C (pre A outs) (fr "r.ans") C.Lans (fr "r.al")) env s3 >>= fun s4 =>
              Node.run (rcircuit C A kA a) kA HB (clear2 C) env s4) := by
  simp only [handle, ho, if_pos hi, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_pure,
    Body.run_ownPart HB C A kA a (opre A) i]
  rw [encS_eq, run_readQuery C A kA a _ s env ins (fE_q C inst il st) (fE_ql C inst il st),
    bind_assoc]
  simp only [pure_bind, bind_assoc]

theorem run_B_bad (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (o : String)
    (ho : ∀ i, o.toNat? = some i → 3 ≤ i) (ins outs : List (Ref × Size)) (env : String → ℕ)
    (σ : Store) :
    Node.run (rcircuit C A kA a) kA HB (handle C (opre A) o (pre A ins) (pre A outs)) env σ = failure := by
  have : handle C (opre A) o (pre A ins) (pre A outs) = .oracle o [] [] := by
    simp only [handle]
    split
    · rename_i i hi; rw [if_neg (by have := ho i hi; omega)]
    · rfl
  rw [this, Node.run_oracle]
  simp [HB]

theorem wordOf_le_L (A : Implementation) (kA : ℕ) (env : String → ℕ) (s : Store) (L : ℕ)
    (ins : List (Ref × Size))
    (hL : ∀ rc ∈ ins.take 2, rc.2.eval kA env * widthAt A kA env rc.1 ≤ L)
    (xs : List (List ℕ × ℕ)) (hxs : some xs ∈ (ins.mapM (rdA A kA env s)).run.support) :
    (Program.wordOf xs).length ≤ L := by
  rw [rdA_eq] at hxs
  have h1 := wordOf_le A kA env ins xs (mem_support_mapM_rdA A kA env s ins xs hxs)
  refine le_trans h1 ?_
  cases ins with
  | nil => simp [qBound]
  | cons rc rest =>
    simp only [qBound]
    exact hL rc (by simp)

/-- What channel `i` does at the constants `C` (the body of `ChanOK`). -/
def ChanAt (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (C : Consts)
    (hC : C.S = S) (i : Fin 3) : Prop :=
  ∀ (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (w : List Bool),
    1 ≤ C.κ → WideEnough C → Good C st → KeyLaw S hS keyW → w.length ≤ C.L →
    ∃ X : List Bool × St C.κ → PMF (Option Store),
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C (chanAlg i.val), clear1 C]) env
          (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run =
        (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).bind X ∧
      ∀ q ∈ (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).support,
        ∀ o ∈ (X q).support, ∃ F, o = some (Eg C F ++ s.prefixed ap) ∧ Post C inst il q.1 q.2 F

/-- **One replaced oracle node** at the constants `C`, from the three channels at `C`. -/
theorem oracle_step {S : ℕ} {hS : 0 < S}
    {keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)}
    (C : Consts) (hC : C.S = S) (hchs : ∀ i, ChanAt S hS keyW C hC i)
    (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (o : String) (ins outs : List (Ref × Size))
    (env : String → ℕ) (st : St C.κ) (s : Store)
    (hκ : 1 ≤ C.κ) (hw : WideEnough C) (hG : Good C st) (hK : KeyLaw S hS keyW)
    (hL : ∀ rc ∈ ins.take 2, rc.2.eval kA env * widthAt A kA env rc.1 ≤ C.L) :
    (Node.run (rcircuit C A kA a) kA HB
        (handle C (opre A) o (ins.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))
          (outs.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))) env (encS C inst il st s)).run =
      ((Node.run A kA (HA (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)))) (.oracle o ins outs)
          env s).run.run st).map fun q => q.1.map (encS C inst il q.2) := by
  change (Node.run (rcircuit C A kA a) kA HB (handle C (opre A) o (pre A ins) (pre A outs)) env
    (encS C inst il st s)).run = _
  by_cases hgood : ∃ i, o.toNat? = some i ∧ i < 3
  · obtain ⟨i, ho, hi⟩ := hgood
    have hch := hchs ⟨i, hi⟩
    rw [run_B_ch C A kA a inst il st o i hi ho ins outs env s,
      run_A_ch A kA _ o i hi ho ins outs env s, runA_bind, run_liftA, PMF.bind_map,
      PMF.map_bind, SigabaNeo.Circuit.Ports.runB_bind]
    apply SigabaNeo.Circuit.Ports.pmf_bind_congr
    intro o' ho'
    cases o' with
    | none => simp
    | some xs =>
      simp only [Function.comp_apply]
      obtain ⟨X, hX, hXs⟩ := hch A kA a inst il (penv (opre A) env) st s (Program.wordOf xs) hκ hw hG hK
        (wordOf_le_L A kA env s C.L ins hL xs ho')
      rw [SigabaNeo.Circuit.Ports.runB_bind, hX, PMF.bind_bind, runA_lift_bind, PMF.map_bind]
      apply SigabaNeo.Circuit.Ports.pmf_bind_congr
      intro q hq
      rw [run_liftA, PMF.map_comp]
      calc _ = (X q).bind (fun _ =>
            (WR A kA env outs s q.1).run.map (Option.map (encS C inst il q.2))) :=
            SigabaNeo.Circuit.Ports.pmf_bind_congr _ (fun o ho => by
              obtain ⟨F, rfl, hP⟩ := hXs q hq o ho
              simp only
              rw [run_ansTail C A kA a inst il q.1 q.2 F s env outs hP hw, run_bind_pure'])
        _ = _ := by rw [PMF.bind_const]; rfl
  · have ho : ∀ i, o.toNat? = some i → 3 ≤ i := by
      intro i h; by_contra h'; exact hgood ⟨i, h, by omega⟩
    rw [run_B_bad C A kA a o ho ins outs env, run_A_bad A kA _ o ho ins outs env s, runA_bind,
      run_liftA, PMF.bind_map]
    rw [PMF.map_bind]
    symm
    refine Eq.trans (congrArg (PMF.bind _) (funext fun o' => ?_)) (PMF.bind_const _ _)
    cases o' <;> simp [PMF.pure_map]

/-- **Part 1 from the channels.** -/
theorem oracleGoal_of {S : ℕ} {hS : 0 < S}
    {keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)}
    (h0 : ChanOK S hS keyW 0) (h1 : ChanOK S hS keyW 1) (h2 : ChanOK S hS keyW 2) :
    OracleGoal S hS keyW := by
  intro C hC A kA a inst il o ins outs env st s _ hκ hw hG hK hL
  refine oracle_step C hC (fun i => ?_) A kA a inst il o ins outs env st s hκ hw hG hK hL
  obtain ⟨i, hi⟩ := i
  obtain _ | _ | _ | i := i
  · exact h0 C hC
  · exact h1 C hC
  · exact h2 C hC
  · omega

end AdvancedCryptography.ExpLUT.Red.Oracle

end
