import PE.RingBTVW.LayerKeyProposal
import PE.RingBTVW.LayerRowLayout
import PE.RingBTVW.Prog.KeyTrySimLaw

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open Matrix Fresh Family RingBTVW.Algo Cslib

/-- The simulated sampler shares the first 90 tapes with the real sampler:
tape two contains the simulated matrix, and the real trapdoor tapes are unused. -/
def simTryStore (N K k d P : ℕ) (cf : RingBTVW.Prog.KeyCfg) (pub mat : List Bool) : Store 90 :=
  fun i => tryStore N K k d P cf pub mat [] [] ⟨i.val,Nat.lt_trans i.isLt (by decide : 90 < 101)⟩

section
variable {n N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k)
variable (pk : MPK (paramsAt (N := N) n hk) (Fin c.d) (TrapCol k))
variable (cf : RingBTVW.Prog.KeyCfg) (hc : cf.Valid hk c)
variable (W : Matrix (Fin c.d) (Fresh.Col k) (Rq N K))

/-- Each proposal reads the public row fields and applies the simulated
trapdoor to the same gadget decomposition used by the game. -/
theorem simTry_word (l : List Bool) :
    keyTrySimW N K k c.d cf.B cf.sW ((publicCodec n hk c).enc pk) (colsW N K k c.d W) l =
      (publicCodec n hk c).enc pk ++ (keyEnc (N := N) (K := K) c).enc (keyOfOutput
        (boxTry c.Small (shortMap pk) c.dec (simTrap (Wt := TrapCol k) W) pk.p
          (keyEmbE cf.B hc.hB cf.m hc.hm (bitsOf cf.m l)))) := by
  let p := keyEmbE cf.B hc.hB cf.m hc.hm (bitsOf cf.m l)
  have proposal : embW ((c.d+nT k)*N) cf.B K l = shortW N K p := by
    rw [← nCoef_trap]; exact embW_eq ..
  obtain ⟨left,right,last⟩ := public_parts hk c pk
  unfold keyTrySimW
  dsimp only
  rw [left,right,last,proposal,public_shortMap hk c pk p,subRW_enc,decW_vec hk hc.h0,
    ← hc.hdec,simShiftW_eq,simSubW_eq,← nCoef_trap,ballW_shortW hc.hsl rfl,← hc.hSmall]
  let z := c.dec (pk.p - shortMap pk p)
  let x := p - simTrap (Wt := TrapCol k) W z
  change _ ++ (if decide (x ∈ c.Small) = true then shortW N K x ++ vecW N K z else _) =
    _ ++ (keyEnc c).enc (keyOfOutput (if x ∈ c.Small then some (x,z) else none))
  by_cases hx : x ∈ c.Small
  · simp only [hx,decide_true,ite_true,keyOfOutput,keyEnc_eq,shortW,List.append_assoc]
    rfl
  · simp only [hx,decide_false,Bool.false_eq_true,ite_false,keyOfOutput,keyEnc_zero]

include hc in
theorem simTryStore_law :
    let pub := (publicCodec n hk c).enc pk
    let s := simTryStore N K k c.d pub.length cf pub (colsW N K k c.d W)
    ProgKey.keyTrySimCoinsP.law s = (keyLaw c.Big c.Small c.hBig c.dec pk
      (simTrap (Wt := TrapCol k) W)).map (fun o => Function.update s 0
        (pub ++ (keyEnc c).enc (keyOfOutput o))) := by
  intro pub s
  have base : c.d*(N*K)+nT k*(N*K) ≤ pub.length := by
    dsimp only [pub]
    rw [(publicCodec n hk c).length]
    simp only [len_fin,len_trapCol,Nat.one_mul,nT]
    omega
  have coins : keyLaw c.Big c.Small c.hBig c.dec pk (simTrap (Wt := TrapCol k) W) =
      (BitString.uniformList cf.m).map (fun l => boxTry c.Small (shortMap pk) c.dec
        (simTrap (Wt := TrapCol k) W) pk.p (keyEmbE _ hc.hB _ hc.hm (bitsOf _ l))) := by
    generalize_proofs hbig
    revert hbig
    rw [hc.hBig]
    intro hbig
    exact RingBTVW.Algo.keyLaw_coins ..
  rw [coins,PMF.map_comp]
  rw [ProgKey.law_keyTrySimCoinsP (N := N) (K := K) (k := k) (d := c.d)
    (P := pub.length) (m := cf.m) (B := cf.B) hc.hK0 s
    (fun i lo => ite_eq_left (Or.inl ⟨lo,i.isLt⟩)) rfl rfl base
    (length_matW _ _ _) hc.hsl rfl]
  · congr 1
    funext l
    exact congrArg (Function.update s 0) (simTry_word hk c pk cf hc W l)
  all_goals exact List.length_replicate ..
end

/-- The key sampler on its initialized tapes gives the selected oracle's exact
answer for every bounded query, even when the query is not a compiled predicate. -/
theorem sampled_key_answer (S t : ℕ) (d : KeyWitness S t) (pk) (w : List Bool)
    (fits : w.length ≤ predicateBound S (t+1)) :
    let n := t+1
    let m := parameterIndex S n
    let c := config m (predicateBound S n)
    let cf := tryConfig m
    let pub := (publicCodec n (digit_capacity m) c).enc pk
    let f := (RegisterExecution.decoded S n w).predicate
    let W := simKeyMat (S := ringAt m n) d.Rm (inputBits d.attributeBits) d.W d.Ψ pk.Bj f
    let s := simTryStore (degree m) (modulusBits m) (digits m) c.d pub.length cf pub
      (colsW (degree m) (modulusBits m) (digits m) c.d W)
    ProgKey.keyTrySimCoinsP.law s = (d.rawAnswer pk w).map (Function.update s 0) := by
  intros
  simp only [KeyWitness.rawAnswer,ite_eq_left fits,PMF.map_comp]
  exact simTryStore_law _ _ pk _ (tryConfig_valid ..) _

private theorem simTryStore_space (N K k d P : ℕ) (cf : RingBTVW.Prog.KeyCfg)
    (pub mat : List Bool) (M : ℕ) (hp : pub.length ≤ M) (hm : mat.length ≤ M)
    (ht : ∀ j, (tryStore N K k d P cf [] [] [] [] j).length ≤ M) (i : Fin 90) :
    (simTryStore N K k d P cf pub mat i).length ≤ M := by
  by_cases h1 : i.val = 1
  · have eq : i = 1 := Fin.ext h1
    subst i
    exact hp
  by_cases h2 : i.val = 2
  · have eq : i = 2 := Fin.ext h2
    subst i
    exact hm
  let j : Fin 101 := ⟨i.val,Nat.lt_trans i.isLt (by decide : 90 < 101)⟩
  have eq : simTryStore N K k d P cf pub mat i = tryStore N K k d P cf [] [] [] [] j := by
    unfold simTryStore tryStore
    dsimp only [j]
    split
    · rfl
    · split <;> first | rfl | omega
  exact eq ▸ ht j

attribute [local irreducible] PolyCost

/-- One polynomial clock and capacity suffice for all public keys and simulated
matrices at a given index, independently of the query and sampled witness. -/
theorem sampled_key_resources (S : ℕ) (hS : 0 < S) :
    ∃ D B L, PolyCost B D ∧ PolyCost L 17 ∧ ∀ n,
      let m := parameterIndex S n
      let c := config m (predicateBound S n)
      ∀ pk (W : Matrix (Fin c.d) (Fresh.Col (digits m)) (Rq (degree m) (modulusBits m))),
      let pub := (publicCodec n (digit_capacity m) c).enc pk
      let s := simTryStore (degree m) (modulusBits m) (digits m) c.d pub.length (tryConfig m)
        pub (colsW (degree m) (modulusBits m) (digits m) c.d W)
      let l := fun i => (s i).length
      ProgKey.keyTrySimCoinsP.timeBoundT l ≤ B n ∧
        ∀ i, ProgKey.keyTrySimCoinsP.lenBoundT l i ≤ L n := by
  obtain ⟨T,hT,templates⟩ := proposal_template_capacity S hS
  let m := parameterIndex S
  let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
  let mat n := columns (m n)*(2*digits (m n))*(degree (m n)*modulusBits (m n))
  have hp : PolyCost pub 17 := (joint_width_degree S hS).mono fun _ => Nat.le_add_right ..
  have hm : PolyCost mat 17 := (((columns_upper S).mul ((PolyCost.const 2).mul (digits_upper S))).mul
    ((ring_upper S).mul (width_upper S))).weaken (by decide)
  let M n := max (pub n) (max (mat n) (T n))
  have hM : PolyCost M 17 := hp.max (hm.max hT)
  let tail := Tape.Prog.seq ProgKey.keyTrySimP (Tape.Prog.clr 3)
  have clock := ((PolyCost.const 23).mul ((hM.add (PolyCost.const 1)).pow 2)).add
    ((PolyCost.const (Tape.Prog.tbC tail)).mul
      ((((PolyCost.const 2).mul hM).add (PolyCost.const 1)).pow (Tape.Prog.tbD tail)))
  refine ⟨_,_,_,clock,(PolyCost.const 2).mul hM,?_⟩
  intro n m' c pk W p s l
  have width : p.length = pub n := (publicCodec n (digit_capacity m') c).length pk
  have fit (i) : l i ≤ M n := by
    apply simTryStore_space
    · rw [width]; exact le_max_left ..
    · rw [colsW,length_matW]; exact (le_max_left ..).trans (le_max_right ..)
    · rw [width]; exact fun j => (templates n j).trans ((le_max_right ..).trans (le_max_right ..))
  have bound := Tape.Prog.ubp_global ProgKey.keyTrySimCoinsP (M n) l fit
  exact ⟨bound.1.trans (ProgKey.timeBound_keyTrySimCoinsP _),
    fun i => (bound.2 i).trans (ProgKey.lenBound_keyTrySimCoinsP_le _)⟩

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
