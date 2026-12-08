import PE.RingBTVW.LayerTemplateClock

namespace AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym Family

private def ballLayout : Asg := [pTop,pTop,pTop,pTop,pC 1] ++ List.replicate 18 pTop
private def analysis := absRun 8 ballP ballLayout
private def sweeps := (analysis.map Prod.snd).getD []

private theorem checked : analysis = some ((analysis.map Prod.fst).getD [],sweeps) := by decide +kernel
private theorem degree_bound : pDegree [17] sweeps ≤ 17 := by decide +kernel

private def radiusPorts : Fin 23 ↪ Fin 256 :=
  ⟨(Fin.castLEEmb (by decide : 101 ≤ 256)) ∘ ProgKeyR.ballR,
    (Fin.castLEEmb (by decide : 101 ≤ 256)).injective.comp (by decide)⟩

private abbrev beforeBall (K : ℕ) : Tape.Prog 256 :=
  ((cp 28 39).seq (clr 39)).seq ((RingBTVW.Prog.prefP K 28 39 41 42).flat.seq (clr 28))

private theorem ball_prepare (K : ℕ) :
    (beforeBall K).LoopFree ∧ (beforeBall K).pcount = 3*K+6 ∧ (beforeBall K).Preserves 10 := by
  refine ⟨⟨⟨trivial,trivial⟩,⟨trivial,loopFree_moveFront ..,trivial⟩,trivial⟩,?_,?_⟩
  · simp only [RingBTVW.Prog.prefP,XProg.flat,pcount,pcount_moveFront]
    omega
  · have moves : (moveFront K (41 : Fin 256) 39 42).Preserves 10 :=
      preserves_iter _ _ (by decide) (preserves_of_preservesB (by decide)) _
    exact ⟨⟨preserves_of_preservesB (by decide),preserves_of_preservesB (by decide)⟩,
      ⟨preserves_of_preservesB (by decide),moves,preserves_of_preservesB (by decide)⟩,
      preserves_of_preservesB (by decide)⟩

private theorem dot_preserves_counter : ProgKeyR.decFP.Preserves 10 :=
  preserves_of_preservesB (by decide +kernel)

private theorem ball_bounds {j} (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17) (unit : ∀ n, l n (u 10) ≤ 1) :
    PolyCost (fun n => (map (radiusPorts.trans u) ballP).timeBoundT (l n)) 34 := by
  let env n := [supB (l n)]
  have params : Degrees env [17] := .cons peak .nil
  have count := (params.polyCost sweeps).weaken degree_bound
  apply ((((PolyCost.const 2).mul peak).add (PolyCost.const 3)).mul count).mono
  intro n
  apply ((absRun_sound 8 ballP checked) (env n) j (radiusPorts.trans u) (radiusPorts.trans u).injective
    (l n) _ (le_supB _)).2
  intro i
  by_cases one : i = 4
  · subst i; exact unit n
  · have slot : aGet ballLayout i.val = pTop := by
      rcases i with ⟨a,ha⟩
      interval_cases a <;> first | rfl | exact (one rfl).elim
    change _ ≤ pEval (env n) (aGet ballLayout i.val)
    rw [slot,pEval_of_isTop (by decide : isTop pTop = true)]
    exact le_supB _ _

private def cleanup :=
  ((XProg.prog (clr (0 : Fin 256))).seq ((XProg.ifBit 40
    (RingBTVW.Prog.putW 0 [true,false,false]) (RingBTVW.Prog.putW 0 [true,true,false])).seq
    (RingBTVW.Prog.clearL RingBTVW.Prog.clrAll))).flat

private theorem cleanup_free : cleanup.LoopFree := by
  have h (xs : List (Fin 256)) : (RingBTVW.Prog.clearL xs).flat.LoopFree := by
    induction xs with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial,ih⟩
  exact ⟨trivial,⟨by repeat constructor,by repeat constructor⟩,h _⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] PolyCost

/-- The rounding and output clock after the arithmetic result has been written.
The single-coefficient counter is the only template needed by this bound. -/
theorem rounding_clock {j} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17) (unit : ∀ n, l n (u 10) ≤ 1) :
    let prep n := map u (beforeBall (modulusBits (parameterIndex S n)))
    let ball := map (radiusPorts.trans u) ballP
    let tail := map u cleanup
    PolyCost (fun n => (prep n).timeBoundT (l n) +
      (ball.timeBoundT ((prep n).lenBoundT (l n)) + tail.timeBoundT
        (ball.lenBoundT ((prep n).lenBoundT (l n))))) 34 := by
  intro prep ball tail
  let K n := modulusBits (parameterIndex S n)
  let ready n := (prep n).lenBoundT (l n)
  have bound := BggLoaderCost.mapped_straight_cost u (fun n => beforeBall (K n)) l (fun n => (ball_prepare _).1)
    (by simp only [(ball_prepare _).2.1]; exact ((PolyCost.const 3).mul (width_upper S)).add (PolyCost.const 6)) peak
  have one n : ready n (u 10) ≤ 1 := by
    change (map u (beforeBall (K n))).lenBoundT _ (u 10) ≤ 1
    rw [lenBoundT_map_apply,lenBoundT_of_preserves _ _ (ball_prepare _).2.2]
    exact unit n
  have ballTime := ball_bounds u ready bound.2 one
  have ballSpace : PolyCost (fun n => supB (ball.lenBoundT (ready n))) 17 :=
    bound.2.mono fun n => Finset.sup_le fun i _ => lenBoundT_le_const ball
      (noGrow_ballP.map _) (le_supB (ready n)) i
  have last := BggLoaderCost.mapped_straight_cost u (fun _ => cleanup) _ (fun _ => cleanup_free)
    (PolyCost.const cleanup.pcount) ballSpace
  exact bound.1.add (ballTime.add last.1)

/-- The actual dot products preserve the counter set by the decryption templates. -/
theorem dot_output_unit {j N K k} (c : Conf N K k) (u : Fin 256 ↪ Fin j) (l : Fin j → ℕ) :
    let entry := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl c)).flat).lenBoundT l
    let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans u
    (map v ProgKeyR.decFP).lenBoundT entry (u 10) ≤ 1 := by
  intro entry v
  change (map v ProgKeyR.decFP).lenBoundT entry (v 10) ≤ 1
  rw [lenBoundT_map_apply,lenBoundT_of_preserves _ _ dot_preserves_counter]
  exact rounding_counter c u l

private theorem seq_lengths {k} (p q : Tape.Prog k) (l : Fin k → ℕ) :
    (p.seq q).lenBoundT l = q.lenBoundT (p.lenBoundT l) := rfl

private theorem read_clock {j} (u : Fin 256 ↪ Fin j) (pub sec psi cipher cols trap rows v : ℕ)
    (radius tail : XProg 256) (l : Fin j → ℕ) :
    let read := RingBTVW.Prog.readOperands pub sec psi cipher cols trap rows v
    (map u (read (radius.seq tail)).flat).timeBoundT l =
      (map u (read radius).flat).timeBoundT l +
        (map u tail.flat).timeBoundT ((map u (read radius).flat).lenBoundT l) := by
  simp only [RingBTVW.Prog.readOperands,XProg.flat,map,timeBoundT_seq,seq_lengths,Nat.add_assoc]

private theorem decoder_clock {j N K k} (u : Fin 256 ↪ Fin j) (hk : 2^K < 2^k) (c : Conf N K k)
    (n : ℕ) (l : Fin j → ℕ) :
    let read := map u (RingBTVW.Prog.readFinal hk c n (RingBTVW.Prog.putW 4 (Algo.decRadW K))).flat
    let tmpl := map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl c)).flat
    let dot := map ((Fin.castLEEmb (by decide : 101 ≤ 256)).trans u) ProgKeyR.decFP
    let prep := map u (beforeBall K)
    let ball := map (radiusPorts.trans u) ballP
    let l₁ := read.lenBoundT l
    let l₂ := tmpl.lenBoundT l₁
    let l₃ := dot.lenBoundT l₂
    let l₄ := prep.lenBoundT l₃
    (map u (RingBTVW.Prog.decFinB hk c n).flat).timeBoundT l =
      read.timeBoundT l + (tmpl.timeBoundT l₁ + (dot.timeBoundT l₂ +
        (prep.timeBoundT l₃ + (ball.timeBoundT l₄ + (map u cleanup).timeBoundT (ball.lenBoundT l₄))))) := by
  dsimp only
  unfold RingBTVW.Prog.decFinB RingBTVW.Prog.readFinal
  rw [read_clock]
  simp only [cleanup,XProg.flat,map,map_map,timeBoundT_seq,seq_lengths,Nat.add_assoc]
  rfl

/-- The entire suffix of the submitted register evaluator: six field reads, counter
installation, three inner products, rounding, framing and scratch cleanup. -/
theorem final_clock {j} (S : ℕ) (hS : 0 < S) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    PolyCost (fun n => (map u (RingBTVW.Prog.decFinB (digit_capacity (m n)) (c n) n).flat).timeBoundT
      (l n)) 35 := by
  intro m c
  let words n := (map u (operandProgram S n)).lenBoundT (l n)
  let entry n := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (c n))).flat).lenBoundT (words n)
  let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans u
  let dot := map v ProgKeyR.decFP
  let after n := dot.lenBoundT (entry n)
  have read := operand_bounds S hS u l space
  have init := template_clock S u words read.2
  have core := initialized_bounds S u words read.2
  have endSpace : PolyCost (fun n => supB (after n)) 17 :=
    core.2.mono fun n => Finset.sup_le fun i _ => lenBoundT_le_const dot
      (ProgKeyR.noGrow_decFP.map v) (le_supB (entry n)) i
  have endClock := rounding_clock S u after endSpace (fun n => dot_output_unit (c n) u (words n))
  apply (read.1.add (init.add (core.1.add endClock))).mono
  intro n
  exact (decoder_clock u (digit_capacity (m n)) (c n) n (l n)).le

/-- The bound applies after the actual two register interpreters in Dec. -/
theorem decryption_final_clock (S : ℕ) (hS : 0 < S) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    PolyCost (fun n => (PE.TapeBanks.first 540
      (RingBTVW.Prog.decFinB (digit_capacity (m n)) (c n) n).flat).timeBoundT
      (Decryption.arithmeticEntry S hS n)) 35 :=
  final_clock S hS ⟨Fin.castAdd 540,Fin.castAdd_injective ..⟩ _ (Decryption.arithmetic_entry_space S hS)

end AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost
