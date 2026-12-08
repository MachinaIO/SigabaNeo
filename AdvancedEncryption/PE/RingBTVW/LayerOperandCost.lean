import PE.RingBTVW.LayerCipherLoaderCost
import PE.RingBTVW.LayerDotCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Family
open RingBTVW.Prog (readOperands readFinal getP prefP fixLen secretCodec lPsi)
open SigabaNeo.Lattices.Algo

private theorem get_count (o len : ℕ) (dst : Fin 256) :
    (getP o len dst).flat.LoopFree ∧ (getP o len dst).flat.pcount = o + 3*len + 6 := by
  obtain ⟨free,count⟩ := BggLoaderCost.tails_count (102 : Fin 256) o
  constructor
  · exact ⟨⟨trivial,free⟩,⟨trivial,loopFree_moveFront ..,trivial⟩,trivial⟩
  · simp only [getP,prefP,XProg.flat,pcount,cp,clr,count,pcount_moveFront]
    omega

private theorem radius_count {j} (t : Fin j) (w : List Bool) :
    (RingBTVW.Prog.putW t w).flat.LoopFree ∧ (RingBTVW.Prog.putW t w).flat.pcount = w.length+1 := by
  induction w with
  | nil => exact ⟨trivial,rfl⟩
  | cons b w ih => exact ⟨⟨trivial,ih.1⟩,by
      simp only [RingBTVW.Prog.putW,XProg.flat,pcount,ih.2,List.length_cons]; omega⟩

private abbrev index := parameterIndex
private noncomputable abbrev cfg (S n) := config (index S n) (predicateBound S n)

/-- The six field reads and the rounding radius immediately preceding template installation. -/
noncomputable def operandProgram (S n : ℕ) :=
  (readFinal (digit_capacity (index S n)) (cfg S n) n
    (RingBTVW.Prog.putW 4 (Algo.decRadW (modulusBits (index S n))))).flat

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] PolyCost

theorem operand_count (S : ℕ) (hS : 0 < S) :
    (∀ n, (operandProgram S n).LoopFree) ∧ PolyCost (fun n => (operandProgram S n).pcount) 17 := by
  let m := index S
  let pub n := fixLen (publicCodec n (digit_capacity (m n)) (cfg S n))
  let sec n := fixLen (secretCodec n (digit_capacity (m n)) (cfg S n))
  let cipher n := fixLen (Encryption.ciphertextCodec (digit_capacity (m n)) (cfg S n) n)
  let psi n := lPsi (N := degree (m n)) (K := modulusBits (m n)) (digit_capacity (m n)) n
  have inp := Decryption.input_degree S hS
  have hp : PolyCost pub 17 := inp.mono fun n => by dsimp only [pub,Decryption.inputBound,Decryption.publicWidth,cfg,m,index]; omega
  have hs : PolyCost sec 17 := inp.mono fun n => by
    change pub n + fixLen (keyEnc (cfg S n)) ≤ _
    dsimp only [Decryption.inputBound,Decryption.publicWidth,pub,cfg,m,index]; omega
  have hc : PolyCost cipher 17 := inp.mono fun n => by dsimp only [Decryption.inputBound,cipher,cfg,m,index]; omega
  have hpsi : PolyCost psi 17 := hc.mono fun n => by
    change psi n ≤ psi n + _
    exact Nat.le_add_right ..
  have v := (ring_upper S).mul (width_upper S)
  have k := digits_upper S
  have cols : PolyCost (fun n => (cfg S n).d) 6 := columns_upper S
  have trap := (PolyCost.const 1).add (((PolyCost.const 2).mul k).add ((PolyCost.const 2).mul k))
  constructor
  · intro n
    exact ⟨(get_count ..).1,(get_count ..).1,(get_count ..).1,(get_count ..).1,(get_count ..).1,
      (get_count ..).1,(radius_count ..).1⟩
  · simp only [operandProgram,readFinal,readOperands,XProg.flat,pcount,(get_count ..).2,(radius_count ..).2,
      Algo.decRadW,length_toBits]
    apply PolyCost.weaken
    · with_reducible repeat' first | exact hp | exact hs | exact hpsi | exact hc | exact v | exact trap
                                   | exact cols | exact width_upper S | exact k | exact PolyCost.const _
                                   | apply PolyCost.add | apply PolyCost.mul | apply PolyCost.sub
    · decide

theorem operand_bounds {j} (S : ℕ) (hS : 0 < S) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => (map u (operandProgram S n)).timeBoundT (l n)) 34 ∧
      PolyCost (fun n => supB ((map u (operandProgram S n)).lenBoundT (l n))) 17 := by
  exact BggLoaderCost.mapped_straight_cost u (operandProgram S) l
    (operand_count S hS).1 (operand_count S hS).2 space

/-- Clock of the actual arithmetic block after the six reads, the radius and the templates. -/
theorem clock_after_operands {j} (S : ℕ) (hS : 0 < S) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let words n := (map u (operandProgram S n)).lenBoundT (l n)
    let entry n := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (cfg S n))).flat).lenBoundT (words n)
    let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans u
    PolyCost (fun n => (map v ProgKeyR.decFP).timeBoundT (entry n)) 35 :=
  initialized_clock S u _ (operand_bounds S hS u l space).2

end AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost
