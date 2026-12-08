import PE.RingBTVW.LayerRoundCost
import PE.RingBTVW.LayerFieldLower

namespace AdvancedEncryption.RingBTVW.LayerProgram.Decryption

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices.Algo PE.TapeBanks Family

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] PolyCost

private abbrev bPorts : Fin 256 ↪ Fin 796 :=
  ⟨DecLayout.bggPort,fun _ _ h => Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val h)⟩
private abbrev aPorts : Fin 28 ↪ Fin 796 :=
  ⟨fun i => Fin.natAdd 256 (Fin.castAdd 512 i), (Fin.natAdd_injective ..).comp (Fin.castAdd_injective ..)⟩
private abbrev rowWidth (N K : ℕ) := lenA N K (K+1) 1
private abbrev extract (N K : ℕ) :=
  (tailsP (tWd OUTW) (rowWidth N K)).seq ((clr (0 : Fin 256)).seq (appendP 0 (tWd OUTW) (rowWidth N K)))
private abbrev copies : Tape.Prog 796 := (cp 257 284).seq (cp 258 540)

private def rowLayout : Asg := [pTop,pTop,pTop,SpecT.pN,SpecT.pN] ++ List.replicate 23 pTop
private def result := absRun 8 addRWP rowLayout
private def sweeps := (result.map Prod.snd).getD []
private theorem checked : result = some ((result.map Prod.fst).getD [],sweeps) := by decide +kernel
private theorem sweep_degree : pDegree [17,6] sweeps ≤ 12 := by decide +kernel

private def limit (N K : ℕ) := K + 2*(K+1)*N

private theorem template_start (N K : ℕ) (l : Fin 796 → ℕ) (i : Fin 28) (hi : i = 3 ∨ i = 4) :
    (distribute N K).lenBoundT l (aPorts i) ≤ limit N K := by
  simp only [distribute,lenBoundT,cp,Prim.lenT,setTapes_lengths]
  split
  · exact DecLayout.initial_width ..
  · rename_i h
    exfalso
    apply h
    rcases hi with rfl | rfl <;> exact List.mem_filter.mpr ⟨List.mem_finRange _,by decide +kernel⟩

private theorem other_bank {k} (port : Fin k → Fin 796) (away : ∀ t, 284 ≤ (port t).val)
    (p : Tape.Prog k) (l : Fin 796 → ℕ) (i : Fin 28) :
    (map port p).lenBoundT l (aPorts i) = l (aPorts i) := by
  apply lenBoundT_of_preserves
  apply preserves_map_of_not_mem
  intro t eq
  have h := congrArg Fin.val eq
  change (port t).val = 256+i.val at h
  have := away t
  omega

private theorem bgg_away (t : Fin 256) : 284 ≤ (DecLayout.bggPort t).val := by
  change 284 ≤ 256+(28+t.val); omega
private theorem gsw_away (t : Fin 256) : 284 ≤ (DecLayout.gswPort t).val := by
  change 284 ≤ 256+(28+(256+t.val)); omega

private noncomputable abbrev loaded (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (BggLoaderCost.familyLoaders S n).lenBoundT (circuitEntry S hS n)
private abbrev bgg (S n : ℕ) :=
  map bPorts (bggProgram (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)))
private abbrev gsw := map DecLayout.gswPort gswProgram
private abbrev readRow (S n : ℕ) :=
  map DecLayout.gswPort (extract (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)))

/-- The two physical register interpreter clocks, each at its actual position in Dec. -/
noncomputable def registerClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  FieldCost.loadedClock S hS n + gsw.timeBoundT ((bgg S n).lenBoundT (loaded S hS n))

private noncomputable def rowInput (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (readRow S n).lenBoundT (gsw.lenBoundT ((bgg S n).lenBoundT (loaded S hS n)))

private theorem row_templates (S n : ℕ) (hS : 0 < S) (i : Fin 28) (hi : i = 3 ∨ i = 4) :
    copies.lenBoundT (rowInput S hS n) (aPorts i) ≤
      limit (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)) := by
  have cpKeep : copies.Preserves (aPorts i) := by
    rcases hi with rfl | rfl <;> apply preserves_of_preservesB <;> decide +kernel
  rw [lenBoundT_of_preserves _ _ cpKeep]
  unfold rowInput readRow gsw bgg loaded BggLoaderCost.familyLoaders DecLayout.loaders
  simp only [lenBoundT,other_bank _ gsw_away,other_bank bPorts (fun t => bgg_away t),other_bank _ bgg_away]
  exact template_start _ _ _ i hi

private theorem field_add_bound (S : ℕ) (l : ℕ → Fin 796 → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17)
    (hl : ∀ n i, i = 3 ∨ i = 4 → l n (aPorts i) ≤
      limit (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))) :
    PolyCost (fun n => (map aPorts addRWP).timeBoundT (l n)) 29 := by
  let cap n := limit (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
  let env n := [supB (l n),cap n]
  have hcap : PolyCost cap 6 := (width_upper S).add (((PolyCost.const 2).mul (digits_upper S)).mul (ring_upper S))
  have vars : Degrees env [17,6] := .cons peak (.cons hcap .nil)
  have count := (vars.polyCost sweeps).weaken sweep_degree
  apply ((((PolyCost.const 2).mul peak).add (PolyCost.const 3)).mul count).mono
  intro n
  apply ((absRun_sound 8 addRWP checked) (env n) _ aPorts aPorts.injective _ _ (le_supB _)).2
  intro i
  by_cases active : i = 3 ∨ i = 4
  · rcases active with rfl | rfl
    · simpa [bnd,rowLayout,aGet,env,SpecT.pN,SpecT.mo,pEval,mEval,cap] using hl n 3 (Or.inl rfl)
    · simpa [bnd,rowLayout,aGet,env,SpecT.pN,SpecT.mo,pEval,mEval,cap] using hl n 4 (Or.inr rfl)
  · have slot : aGet rowLayout i.val = pTop := by
      rcases i with ⟨a,ha⟩
      interval_cases a <;> first | rfl | exact (active (Or.inl rfl)).elim | exact (active (Or.inr rfl)).elim
    change _ ≤ pEval (env n) (aGet rowLayout i.val)
    rw [slot,pEval_of_isTop (by decide : isTop pTop = true)]
    exact le_supB _ _

private abbrev add := map aPorts addRWP
private abbrev outputCopy : Tape.Prog 796 := cp 2 256
private noncomputable abbrev finish (S n : ℕ) :=
  let m := parameterIndex S n
  PE.TapeBanks.first 540 (RingBTVW.Prog.decFinB (digit_capacity m) (config m (predicateBound S n)) n).flat

/-- All physically charged operations outside the two register interpreters. -/
noncomputable def otherClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  let r := rowInput S hS n
  let g := gsw.lenBoundT ((bgg S n).lenBoundT (loaded S hS n))
  let a := copies.lenBoundT r
  (2*inputBound S n hS+2) + BggLoaderCost.loaderClock S hS n + FieldCost.projectionClock S hS n +
    (readRow S n).timeBoundT g + copies.timeBoundT r + add.timeBoundT a +
    outputCopy.timeBoundT (add.lenBoundT a) + (finish S n).timeBoundT (arithmeticEntry S hS n) + 8

private theorem seq_len {k} (p q : Tape.Prog k) (l : Fin k → ℕ) :
    (p.seq q).lenBoundT l = q.lenBoundT (p.lenBoundT l) := rfl

private theorem row_clock (N K : ℕ) (l : Fin 796 → ℕ) :
    let b := map bPorts (bggProgram N K)
    let read := map DecLayout.gswPort (extract N K)
    let after := b.lenBoundT l
    let g := gsw.lenBoundT after
    let r := read.lenBoundT g
    (second 256 (cipherRowProgram N K)).timeBoundT l =
      b.timeBoundT l + gsw.timeBoundT after + read.timeBoundT g + copies.timeBoundT r +
        add.timeBoundT (copies.lenBoundT r) := by
  simp only [cipherRowProgram,addRegisterRows,gswRowProgram,first,second,map,map_map,timeBoundT_seq,seq_len,copies,Nat.add_assoc]
  rfl

private theorem row_output (N K : ℕ) (l : Fin 796 → ℕ) :
    (second 256 (cipherRowProgram N K)).lenBoundT l = add.lenBoundT (copies.lenBoundT
      ((map DecLayout.gswPort (extract N K)).lenBoundT (gsw.lenBoundT ((map bPorts (bggProgram N K)).lenBoundT l)))) := by
  simp only [cipherRowProgram,addRegisterRows,gswRowProgram,first,second,map,map_map,seq_len,copies]
  rfl

/-- Exact separation of interpreter clocks on the shared tape bank. -/
theorem clock_split (S n : ℕ) (hS : 0 < S) :
    (machine S n hS).time = registerClock S hS n + otherClock S hS n := by
  rw [BggLoaderCost.machine_clock]
  have b : (bgg S n).timeBoundT (loaded S hS n) =
      FieldCost.loadedClock S hS n + FieldCost.projectionClock S hS n := by
    simp only [bgg,bggProgram,map,map_map,timeBoundT_seq]; rfl
  unfold otherClock registerClock arithmeticEntry
  simp only [finishRowProgram,timeBoundT_seq,row_clock,row_output]
  change _ + (_ + ((((bgg S n).timeBoundT (loaded S hS n) + _) + _) + _ + _ + (_ + _))) + 8 = _
  rw [b]
  exact (show ∀ i l b p g r c a o f : ℕ, i+(l+(((((b+p+g)+r)+c)+a)+(o+f)))+8 =
    (b+g)+(i+l+p+r+c+a+o+f+8) from by intros; omega) _ _ _ _ _ _ _ _ _ _

private theorem noGrow_space {j} (p : Tape.Prog j) (h : p.NoGrow) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => supB (p.lenBoundT (l n))) 17 :=
  space.mono fun n => Finset.sup_le fun i _ => lenBoundT_le_const _ h (fun t => le_supB _ t) i

private theorem straight_clock {j} (p : Tape.Prog j) (free : p.LoopFree) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) : PolyCost (fun n => p.timeBoundT (l n)) 17 := by
  apply ((PolyCost.const p.pcount).mul (((PolyCost.const 2).mul
    (space.add (PolyCost.const p.pcount))).add (PolyCost.const 5))).mono
  intro n
  exact (timeBoundT_le_timeBound ..).trans (timeBound_le_pcount p free _)

theorem otherClock_upper (S : ℕ) (hS : 0 < S) : PolyCost (otherClock S hS) 41 := by
  let m := parameterIndex S
  let N n := degree (m n)
  let K n := modulusBits (m n)
  let l := loaded S hS
  let after n := (bgg S n).lenBoundT (l n)
  let g n := gsw.lenBoundT (after n)
  let r := rowInput S hS
  let a n := copies.lenBoundT (r n)
  have proj := FieldCost.projection_after_loop S bPorts l (BggLoaderCost.both_loader_bounds S hS).2
  have pc : PolyCost (FieldCost.projectionClock S hS) 41 := proj.1
  let st := stepSpec_simGsw 1 1 1 1
  have step : VStep _ _ _ _ := ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩
  have keep : gswProgram.NoGrow := noGrow_flat_compileA cipherGswCert step (rloopC (.gate RES IA IB))
  have gs := noGrow_space gsw (keep.map _) after proj.2
  have w : PolyCost (fun n => rowWidth (N n) (K n)) 8 :=
    ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul ((ring_upper S).mul (width_upper S))
  have ex := BggLoaderCost.mapped_straight_cost DecLayout.gswPort (fun n => extract (N n) (K n)) g
    (fun n => ⟨(BggLoaderCost.tails_count ..).1,trivial,loopFree_appendP ..⟩)
    (by simp only [pcount,(BggLoaderCost.tails_count ..).2,pcount_appendP]
        exact (w.add (PolyCost.const 1)).add ((PolyCost.const 1).add (((PolyCost.const 2).mul w).add (PolyCost.const 1)))) gs
  have cpTime := straight_clock copies ⟨trivial,trivial⟩ r ex.2
  have aSpace := noGrow_space copies rfl r ex.2
  have addTime := field_add_bound S a aSpace (fun n => row_templates S n hS)
  have outTime := straight_clock outputCopy trivial _ (noGrow_space add (noGrow_addRWP.map _) a aSpace)
  have init := (front_upper S hS).add ((distribution_clock_upper S hS).add (BggLoaderCost.both_loader_bounds S hS).1)
  have input := ((PolyCost.const 2).mul (input_degree S hS)).add (PolyCost.const 2)
  exact (((((((input.add init).add pc).add ex.1).add cpTime).add addTime).add outTime).add
    (FinalDotCost.decryption_final_clock S hS)).add (PolyCost.const 8)

/-- All other operations together have tight degree 41. -/
theorem otherClock_tight (S : ℕ) (hS : 0 < S) :
    TightCost (otherClock S hS) (.polynomial 41 (by decide)) := by
  apply TightCost.of_polynomial _ ((otherClock_upper S hS).costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have low := FieldCost.projection_lower S n hS
  have inc : FieldCost.projectionClock S hS n ≤ otherClock S hS n := by
    dsimp only [otherClock]; omega
  rw [one_mul]
  convert (show (n : ℝ)^41 ≤ (otherClock S hS n : ℝ) from by exact_mod_cast low.trans inc) using 1
  norm_num

end AdvancedEncryption.RingBTVW.LayerProgram.Decryption
