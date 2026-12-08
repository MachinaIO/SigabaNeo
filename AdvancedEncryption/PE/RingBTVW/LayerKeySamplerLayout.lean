import PE.RingBTVW.LayerKeyCost
import PE.RingBTVW.LayerDecryptionCost
import PE.RingBTVW.LayerKeySamplerCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym AdvancedEncryption.RingBTVW.Prog
open SigabaNeo.Lattices.Algo RingBTVW.Algo

def proposalEnv (top N K k d P : ℕ) (cf : RingBTVW.Prog.KeyCfg) : List ℕ :=
  [top,N,K,k,d,RingBTVW.Algo.nT k,P,cf.B,cf.m]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- On the physical entry produced by initialization and the two moves, coin generation
replaces its output and counter with exactly the bound used by the polynomial certificate. -/
theorem proposalEntry_fits (N K k d P : ℕ) (cf : RingBTVW.Prog.KeyCfg) (l : Fin 101 → ℕ)
    (width : cf.sW.length = K) (M : ℕ) (live : ∀ j, proposalEntry N K k d P cf l j ≤ M) :
    let a := proposalEntry N K k d P cf l
    Function.update (Function.update a 3 (a 25)) 41 (a 25) ≤
      bnd (proposalEnv M N K k d P cf) KeyV.σKR := by
  intro a i
  have coin : a 25 = cf.m := (proposalEntry_static N K k d P cf l 25
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (List.length_replicate ..)
  have static (j : Fin 101) (h1 : j ≠ 1) (h2 : j ≠ 2) (hc : j ≠ 41)
      (he : j ≠ 90) (ht : j ≠ 91) : a j = (tryStore N K k d P cf [] [] [] [] j).length :=
    proposalEntry_static N K k d P cf l j h1 h2 hc he ht
  rw [coin]
  by_cases scratch : (26 ≤ i.val ∧ i.val < 90 ∨ 94 ≤ i.val ∧ i.val < 100) ∧ i.val ≠ 41
  · have ne (j : Fin 101) (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Fin.val e)
    rw [Function.update_of_ne (ne 41 scratch.2),Function.update_of_ne (ne 3 (by change i.val ≠ 3; omega)),
      static i (ne 1 (by change i.val ≠ 1; omega)) (ne 2 (by change i.val ≠ 2; omega)) (ne 41 scratch.2)
        (ne 90 (by change i.val ≠ 90; omega)) (ne 91 (by change i.val ≠ 91; omega))]
    simp [tryStore,scratch.1]
  have cases : i.val < 26 ∨ i.val = 41 ∨ i.val = 90 ∨ i.val = 91 ∨ i.val = 92 ∨ i.val = 93 ∨ i.val = 100 := by
    have := i.isLt; omega
  have tape : i.val ∈ List.range 26 ++ [41,90,91,92,93,100] := by
    rcases cases with h | h
    · exact List.mem_append_left _ (List.mem_range.mpr h)
    · apply List.mem_append_right
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  simp only [show List.range 26 ++ [41,90,91,92,93,100] =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,41,90,91,92,93,100] by decide,
    List.mem_cons,List.not_mem_nil,or_false] at tape
  rcases tape with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  all_goals rw [show i = Fin.ofNat 101 i.val from Fin.ext (Nat.mod_eq_of_lt i.isLt).symm,v]
  all_goals simp only [Function.update_apply]; norm_num
  all_goals try rw [static _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals simp [tryStore,bnd,aGet,KeyV.σKR,KeyV.qN,KeyV.qK,KeyV.qNK,KeyV.qm,KeyV.qP,KeyV.mo,
      pTop,pC,pEval,mEval,proposalEnv,width,Tape.Prog.length_powW]
  all_goals first | apply live | (ring_nf; omega)

open Family in
/-- The proposal term of the assembled KeyGen clock, evaluated after the two moves.
The only remaining space obligation concerns the largest live word on entry. -/
theorem initialized_proposal_clock (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 101 → ℕ) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    let entry n := proposalEntry (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (tryConfig (m n)) (l n)
    PolyCost (fun n => supB (entry n)) 17 →
      PolyCost (fun n => ProgKeyR.keyTryRCoinsP.timeBoundT (entry n)) 36 := by
  intro m pub entry peak
  let M n := supB (entry n)
  let env n := proposalEnv (M n) (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (tryConfig (m n))
  have hp : PolyCost pub 17 := (Decryption.input_degree S hS).mono fun n => by
    dsimp only [pub,m,Decryption.inputBound]; omega
  have hb : PolyCost (fun n => boxBits (m n)) 2 := (PolyCost.const _).mul ((scale_upper S).pow 2)
  have trap := (PolyCost.const 1).add (((PolyCost.const 2).mul (digits_upper S)).add
    ((PolyCost.const 2).mul (digits_upper S)))
  have coords : PolyCost (fun n => (tryConfig (m n)).m) 12 := by
    simp only [proposal_length]
    exact (((columns_upper S).add trap).mul (ring_upper S)).mul hb
  apply proposal_clock_degree env entry
  · exact .cons peak <| .cons (ring_upper S) <| .cons (width_upper S) <| .cons (digits_upper S) <|
      .cons (columns_upper S) <| .cons trap <| .cons hp <| .cons hb <| .cons coords .nil
  · intro n
    exact proposalEntry_fits _ _ _ _ _ _ _ ((tryConfig_valid (m n) (predicateBound S n)).hsl) _
      (fun j => le_supB (entry n) j)
  · exact fun n j => le_supB (entry n) j

end AdvancedEncryption.RingBTVW.LayerProgram
