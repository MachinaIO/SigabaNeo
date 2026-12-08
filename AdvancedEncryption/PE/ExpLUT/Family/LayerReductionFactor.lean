import PE.ExpLUT.Family.LayerReductionTestCost
import PE.ExpLUT.Family.LayerDecryptionCost
import PE.RingBTVW.LayerRowState

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline PE.Generic PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog
open Cslib

variable (S t : ℕ) (hS : 0 < S)
local notation "layers" => (t+1)
local notation "dims" => dimensions (address S) layers
local notation "cd" => layerCodes (n := t+1) hS (wordEnc dims layers)
local notation "K" => queryWidth S t
local notation "W" => decodedWidth dims
local notation "cap" => stateBound cd W
local notation "ref" => instR dims []

noncomputable abbrev handlers := handlersP cd (boundedComponents S t hS ref) K [] W
noncomputable abbrev queryBudget := handlerQ0 (componentBounds S t hS ref) [] + handlerQ1 cd K []*3

theorem answer_degree (h : 0 < S) : PolyCost (fun t => answerWidth (dimensions (address S) (t+1)) (t+1)) 11 := by
  apply (Address.dec_input_upper S h).mono
  intro t
  let D := dimensions (address S) (t+1)
  change codecSize (mpkEncAt D (t+1)) + codecSize (keyEnc D) + codecSize (ctEncAt D (t+1)) ≤
    2*((PE.paramsWord (Growing.univ S h (t+1)) (linearUseParams (t+1))).length +
      codecSize (mpkEncAt D (t+1)) + codecSize (keyEnc D) + t*2^address S*address S +
      2^address S + codecSize (ctEncAt D (t+1))) + 4
  exact (show ∀ a b c e f g : ℕ, a+b+c ≤ 2*(e+a+b+f+g+c)+4 from by intros; omega) _ _ _ _ _ _

/-- The physical challenge serializer emits polynomially many ring words. -/
theorem challengeWords_degree (h : 0 < S) :
    PolyCost (fun t => challengeWords (dimensions (address S) (t+1)) (t+1)) 11 := by
  apply (answer_degree S h).mono
  intro t
  let D := dimensions (address S) (t+1)
  have width : 0 < D.N*D.K := Nat.mul_pos D.N_pos D.K_pos
  exact (Nat.le_mul_of_pos_right _ width).trans
    ((challengeWords_bits D (t+1)).le.trans (Nat.le_add_left ..))

attribute [local irreducible] PolyCost
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 14000 in
set_option backward.isDefEq.respectTransparency false in
/-- All three compiled adaptive oracle handlers have polynomial state counts,
uniformly over the operation selected by the adversary. -/
theorem handler_states : ∃ d, ∀ o, PolyCost (fun t => (handlers S t hS o).states) d := by
  let k := PolyCost.const
  let b := address S
  let D t := dimensions b (t+1)
  obtain ⟨N,Kd,_,_⟩ := dimBounds b
  let word := (N.mul Kd).succIndex
  let each := (cipherEntrySize_degree S).succIndex.add ((k 60).mul (((k 2).mul word).add (k 1)))
  let ch := (k serializerOverhead).add ((challengeWords_degree S hS).mul each)
  have chal (μ : Bool) : PolyCost (fun t => (challengeProgram (D t) (t+1) S μ).size) 26 :=
    ch.mono fun t => challengeProgram_size ..
  let clear := (setTapes (fun _ : Fin 472 => []) ((List.finRange 472).filter (· ≠ 0))).size
  let clr := (Tape.Prog.clr (1 : Fin 358)).size
  let chalPort := ((((k clr).add (chal true)).add ((k clr).add (chal false))).add (k 1)).add (k clear)
  let pub := (publicProgram_degree S).succIndex.add (k clear)
  obtain ⟨_,key⟩ := KeyOracle.handler_size hS
  let setup := setupHandler_size_degree S (by decide : 38 ≤ 470)
  let auth := (Authorization.resources hS).1
  let cut := ((PolyCost.index.mul (k (2^b))).mul (k b)).add (k (2^b))
  let attr := (k 8).mul PolyCost.index.succIndex
  let glue := ((((k 1530).add ((k 864).mul attr)).add (k (468*1))).add ((k 264).mul cut)).add (k (60*0))
  let total := glue.add ((k 2).mul ((((setup.add pub).add key).add auth).add chalPort))
  refine ⟨_,fun o => total.mono fun t => ?_⟩
  rw [handlers,states_handlersP]
  exact size_handlerProgP_le ..

set_option maxHeartbeats 1200000 in
/-- With polynomial state counts and a polynomial query clock, the full registry
test, including its decoder and the guarded distinguisher, has polynomial overhead. -/
theorem factor_poly {a b : ℕ}
    (states : ∀ o, PolyCost (fun t => (handlers S t hS o).states) a)
    (clock : PolyCost (fun t => queryBudget S t hS) b) :
    ∃ d, PolyCost (fun t => testFactor S t hS) d := by
  let c := PolyCost.const
  let capacity (t : ℕ) := handlerInput (dimensions (address S) (t+1)) (t+1)
  let pp (t : ℕ) := Post 0 (capacity t) (8*(t+1)) 1
  let dec (t : ℕ) := decoder S (t+1)
  let word t := (PE.paramsWord (Growing.univ S hS (t+1)) (linearUseParams (t+1))).length
  have capDeg : PolyCost capacity 11 := (handler_input_degree S).succIndex
  let attr := (c 8).mul PolyCost.index.succIndex
  have wlen (t : ℕ) : word t = 4*(t+1)+3 := by
    simp only [word,PE.paramsWord,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,
      List.length_append,Tape.Prog.length_frame,List.length_nil,List.length_replicate]
    change 2*(t+1)+1+(2*(t+1)+1+(2*0+1+0)) = _; omega
  have wl : PolyCost word 1 := (((c 4).mul PolyCost.index.succIndex).add (c 3)).mono fun t => (wlen t).le
  let coeff := RingBTVW.LayerProgram.Hybrids.post_coefficients (by decide : 1 ≤ 11) capDeg attr
  have pt : PolyCost (fun t => postA (capacity t) (8*(t+1)) 1 + postB (capacity t) (8*(t+1)) 1) 22 :=
    coeff.mono fun t => Nat.add_le_add_left (Nat.le_add_right ..) _
  have pst : PolyCost (fun t => (pp t).states) 1 := by
    simp only [pp,states_post_eq]; exact (c 1546).add ((c 288).mul (attr.add (c 1)))
  have dt : PolyCost (fun t => (dec t).time) 22 := (decoder_cost S).succIndex.mono fun t => (dec t).time_le_cost
  have ds : PolyCost (fun t => (dec t).states) 22 := by
    apply (decoder_cost S).succIndex.mono
    intro t
    have h := Machine.descLen_ge (dec t)
    have p : 0 < 3^(dec t).tapes := by positivity
    have one : 0 < 4 + 4*(dec t).tapes+Nat.size (dec t).states := by omega
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans
      ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_right _ one))).trans
      (h.trans (dec t).descLen_le_cost)
  let digits := dt.size.mono (fun t => clockDigits_length_le_size (dec t).tapes (dec t).time)
  let Z t := 1 + ∑ o, (9+(handlers S t hS o).states)
  have z : PolyCost Z a := by
    simp only [Z,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    with_reducible
      apply PolyCost.weaken
      · repeat' first | exact states _ | exact PolyCost.const _ | apply PolyCost.add
      · simp
  let slope := (((clock.add ((c 2).mul (answer_degree S hS))).add (c (4*3))).add ((c 4).mul capDeg)).add (c 38)
  let full := (((c 11).mul slope).add (c 10)).add pt
  let heads := (digits.add ((c 2).mul ds)).add ((c 2).mul pst)
  let tables := ((c 4).mul ((c (3^3)).mul z)).mul (wl.add (c 3))
  let rows := (((heads.add tables).add ((c 2).mul slope.size)).add full.size).add (c 108)
  let k := 14+8+2*3+475+11
  let bound := ((((((c 60).mul rows).mul (c (3^k))).mul ((c (5+4*k)).add rows.size)).add ((c 11).mul dt)).add
    ((c 11).mul full)).add (c 24)
  exact ⟨_,bound⟩

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
