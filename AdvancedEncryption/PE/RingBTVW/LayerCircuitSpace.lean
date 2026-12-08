import PE.RingBTVW.LayerOperandCost
import PE.RingBTVW.LayerFieldCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.Decryption

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM Family
open SigabaNeo.Lattices.Algo PE.TapeBanks

private def bggPorts : Fin 256 ↪ Fin 796 :=
  ⟨DecLayout.bggPort,fun _ _ h => Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val h)⟩
private abbrev width (N K : ℕ) := lenA N K (K+1) 1
private abbrev takeRow (N K : ℕ) : Tape.Prog 256 :=
  (tailsP (tWd OUTW) (width N K)).seq ((clr 0).seq (appendP 0 (tWd OUTW) (width N K)))
private abbrev addRows : Tape.Prog 540 :=
  (cp 1 28).seq ((cp 2 284).seq (first 512 addRWP))

private theorem space_nogrow {j d} (p : Tape.Prog j) (hp : p.NoGrow) (l : ℕ → Fin j → ℕ)
    (peak : PolyCost (fun n => supB (l n)) d) :
    PolyCost (fun n => supB (p.lenBoundT (l n))) d :=
  peak.mono fun n => Finset.sup_le fun i _ => Sym.lenBoundT_le_const p hp (le_supB (l n)) i

/-- Full 796-tape store on entry to the final decryption code, after both register
interpreters, both projections, row addition and the copy to tape two. -/
noncomputable def arithmeticEntry (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  let m := parameterIndex S n
  let loaded := (BggLoaderCost.familyLoaders S n).lenBoundT (circuitEntry S hS n)
  (cp (2 : Fin 796) 256).lenBoundT
    ((second 256 (cipherRowProgram (degree m) (modulusBits m))).lenBoundT loaded)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
attribute [local irreducible] PolyCost

private theorem row_exit (N K : ℕ) (l : Fin 796 → ℕ) :
    (second 256 (cipherRowProgram N K)).lenBoundT l =
      (second 256 addRows).lenBoundT
        ((map DecLayout.gswPort (takeRow N K)).lenBoundT
          ((map DecLayout.gswPort gswProgram).lenBoundT ((map bggPorts (bggProgram N K)).lenBoundT l))) := by
  simp only [cipherRowProgram,addRegisterRows,gswRowProgram,first,second,map,map_map,lenBoundT]
  rfl

private theorem add_nogrow : addRows.NoGrow := by decide +kernel

theorem arithmetic_entry_space (S : ℕ) (hS : 0 < S) :
    PolyCost (fun n => supB (arithmeticEntry S hS n)) 17 := by
  let m := parameterIndex S
  let N n := degree (m n)
  let K n := modulusBits (m n)
  let loaded n := (BggLoaderCost.familyLoaders S n).lenBoundT (circuitEntry S hS n)
  let bgg n := (map bggPorts (bggProgram (N n) (K n))).lenBoundT (loaded n)
  let gsw n := (map DecLayout.gswPort gswProgram).lenBoundT (bgg n)
  have bggSpace : PolyCost (fun n => supB (bgg n)) 17 :=
    (FieldCost.projection_after_loop S bggPorts loaded (BggLoaderCost.both_loader_bounds S hS).2).2
  let st := stepSpec_simGsw 1 1 1 1
  have step : VStep _ _ _ _ := ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩
  have keep : gswProgram.NoGrow :=
    noGrow_flat_compileA cipherGswCert step (rloopC (.gate RES IA IB))
  have gswSpace := space_nogrow _ (keep.map DecLayout.gswPort) bgg bggSpace
  have rowWidth : PolyCost (fun n => width (N n) (K n)) 8 :=
    ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul ((ring_upper S).mul (width_upper S))
  have extract := BggLoaderCost.mapped_straight_cost DecLayout.gswPort (fun n => takeRow (N n) (K n))
    gsw (fun n => ⟨(BggLoaderCost.tails_count ..).1,trivial,loopFree_appendP ..⟩)
    (by simp only [pcount,(BggLoaderCost.tails_count ..).2,pcount_appendP]
        exact (rowWidth.add (PolyCost.const 1)).add
          ((PolyCost.const 1).add (((PolyCost.const 2).mul rowWidth).add (PolyCost.const 1)))) gswSpace
  let row n := (map DecLayout.gswPort (takeRow (N n) (K n))).lenBoundT (gsw n)
  have sum := space_nogrow _ (add_nogrow.map (Fin.natAdd 256)) row extract.2
  have out := space_nogrow (cp (2 : Fin 796) 256) rfl _ sum
  simp only [arithmeticEntry,row_exit]
  exact out

private abbrev finalPorts : Fin 256 ↪ Fin 796 :=
  ⟨Fin.castAdd 540,Fin.castAdd_injective ..⟩

/-- The six operand reads in the submitted Dec, on the physical store reached from its input. -/
theorem operand_clock (S : ℕ) (hS : 0 < S) :
    PolyCost (fun n => (map finalPorts (FinalDotCost.operandProgram S n)).timeBoundT
      (arithmeticEntry S hS n)) 34 :=
  (FinalDotCost.operand_bounds S hS finalPorts _ (arithmetic_entry_space S hS)).1

/-- The three inner products and the final sums in the submitted Dec. -/
theorem dot_clock (S : ℕ) (hS : 0 < S) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    let words n := (map finalPorts (FinalDotCost.operandProgram S n)).lenBoundT (arithmeticEntry S hS n)
    let entry n := (map finalPorts (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (c n))).flat).lenBoundT (words n)
    let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans finalPorts
    PolyCost (fun n => (map v ProgKeyR.decFP).timeBoundT (entry n)) 35 :=
  FinalDotCost.clock_after_operands S hS finalPorts _ (arithmetic_entry_space S hS)

end AdvancedEncryption.RingBTVW.LayerProgram.Decryption
