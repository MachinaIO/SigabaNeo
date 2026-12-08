import PE.RingBTVW.LayerRoundCost
import PE.RingBTVW.Prog.KeyPTimeT

namespace AdvancedEncryption.RingBTVW.LayerProgram.Decryption
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo PE.TapeBanks Family
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000
attribute [local irreducible] PolyCost

private abbrev m := parameterIndex
private abbrev N (S n : ℕ) := degree (m S n)
private abbrev K (S n : ℕ) := modulusBits (m S n)
private noncomputable abbrev cfg (S n : ℕ) := config (m S n) (predicateBound S n)
private abbrev row (S n : ℕ) := lenA (N S n) (K S n) (K S n+1) 1
private abbrev extract (S n : ℕ) := (tailsP (tWd OUTW) (row S n)).seq
  ((clr 0).seq (appendP 0 (tWd OUTW) (row S n)))

private theorem row_states (S : ℕ) : PolyCost (fun n => (cipherRowProgram (N S n) (K S n)).size) 16 := by
  have bits := (ring_upper S).mul (width_upper S)
  have word : PolyCost (row S) 8 := ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul bits
  have off := ((PolyCost.const 2).mul (digits_upper S)).mul bits
  have field := FieldCost.program_size S _ _ ((word.add word).add bits) off
  have ex := polySize_of_pcount (extract S)
    (fun _ => ⟨(BggLoaderCost.tails_count ..).1,trivial,loopFree_appendP ..⟩)
    (by simp only [pcount,(BggLoaderCost.tails_count ..).2,pcount_appendP]
        exact (word.add (PolyCost.const 1)).add ((PolyCost.const 1).add (((PolyCost.const 2).mul word).add (PolyCost.const 1))))
  simp only [cipherRowProgram,addRegisterRows,first,second,size_seq,size_map,bggProgram,gswRowProgram]
  exact (((PolyCost.const _).add field).add ((PolyCost.const _).add ex)).add
    ((PolyCost.const _).add ((PolyCost.const _).add (PolyCost.const _)))

private theorem flat_states : ∀ {k} (p : XProg k), p.flat.size = p.size
  | _, .prog _ => rfl
  | _, .frame e p => by simp only [XProg.flat,size_map,XProg.size_frame,flat_states p]
  | _, .seq p q | _, .ifBit _ p q | _, .ifBlank _ p q => by
    simp only [XProg.flat,size,XProg.size,flat_states p,flat_states q]
  | _, .loop _ p => by simp only [XProg.flat,size,XProg.size,flat_states p]

private theorem template_states (S : ℕ) : PolyCost (fun n =>
    (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (cfg S n))).size) 6 := by
  let lim n := N S n*K S n + N S n + K S n + (columns (m S n) + RingBTVW.Algo.nT (digits (m S n)) + 2*digits (m S n)) + 1
  have two := (PolyCost.const 2).mul (digits_upper S)
  have l : PolyCost lim 6 := (((((ring_upper S).mul (width_upper S)).add (ring_upper S)).add (width_upper S)).add
    (((columns_upper S).add ((PolyCost.const 1).add (two.add two))).add two)).add (PolyCost.const 1)
  apply (((PolyCost.const 10).mul (((PolyCost.const 195).mul l).add (PolyCost.const 36))).add (PolyCost.const 36)).mono
  intro n
  apply RingBTVW.Prog.size_tmplP_le
  intro x hx
  apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := lim n))
  simp only [RingBTVW.Prog.decTmpl,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [Prod.snd,lim]; change _ ≤ N S n*K S n + N S n + K S n +
    (columns (m S n) + RingBTVW.Algo.nT (digits (m S n)) + 2*digits (m S n)) + 1
  all_goals simp only [N,K,digits,show (cfg S n).d = columns (m S n) from rfl]; omega

private theorem final_states (S : ℕ) (hS : 0 < S) : PolyCost (fun n =>
    (RingBTVW.Prog.decFinB (digit_capacity (m S n)) (cfg S n) n).flat.size) 17 := by
  have reads := polySize_of_pcount _ (FinalDotCost.operand_count S hS).1 (FinalDotCost.operand_count S hS).2
  let pref n := (RingBTVW.Prog.prefP (K S n) (28 : Fin 256) 39 41 42).flat
  have pre : PolyCost (fun n => (pref n).size) 2 := by
    apply polySize_of_pcount pref (fun _ => ⟨trivial,loopFree_moveFront ..,trivial⟩)
    simp only [pref,RingBTVW.Prog.prefP,XProg.flat,pcount,pcount_moveFront]
    exact (PolyCost.const 1).add ((((PolyCost.const 3).mul (width_upper S)).add (PolyCost.const 1)).add (PolyCost.const 1))
  let fixed := (ProgKeyR.decFP.size + ((cp (28 : Fin 256) 39).seq (clr 39)).size +
    (clr (28 : Fin 256)).size + ballP.size + (clr (0 : Fin 256)).size +
    (XProg.ifBit (40 : Fin 256) (RingBTVW.Prog.putW 0 [true,false,false]) (RingBTVW.Prog.putW 0 [true,true,false])).size +
    (RingBTVW.Prog.clearL RingBTVW.Prog.clrAll).size)
  apply (((reads.add (template_states S)).add pre).add (PolyCost.const fixed)).mono
  intro n
  simp only [pref,fixed,flat_states,FinalDotCost.operandProgram,RingBTVW.Prog.decFinB,
    RingBTVW.Prog.readFinal,RingBTVW.Prog.readOperands,XProg.size_seq,XProg.size_frame,XProg.size_prog,size_map]
  exact (show ∀ a b c d e f r t g h p x y z v w : ℕ,
    a+(b+(c+(d+(e+(f+(r+(t+(g+(h+(p+(x+(y+(z+(v+w)))))))))))))) ≤
      ((a+(b+(c+(d+(e+(f+r)))))+t)+p)+(g+h+x+y+z+v+w) from by intros; omega)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- State count of the submitted decryption machine, including both register interpreters. -/
theorem machine_states (S : ℕ) (hS : 0 < S) : PolyCost (fun n => (machine S n hS).states) 17 := by
  have front := prefix_states S hS
  have loads := BggLoaderCost.loader_size S
  have rows := row_states S
  have finish := final_states S hS
  apply (((front.add loads).add (rows.add ((PolyCost.const (cp (2 : Fin 796) 256).size).add finish))).add
    (PolyCost.const 4)).mono
  intro n
  simp only [machine,XProg.states_toMachineT,XProg.card_state,XProg.size_prog,program,decryptProgram,
    decryptWithGswLoader,finishRowProgram,first,second,BggLoaderCost.familyLoaders,DecLayout.loaders,size_seq,size_map]
  simp only [Nat.add_assoc]
  exact le_rfl

end AdvancedEncryption.RingBTVW.LayerProgram.Decryption
