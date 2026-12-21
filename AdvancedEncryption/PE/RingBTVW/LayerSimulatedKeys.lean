import PE.RingBTVW.LayerGameBridge
import PE.RingBTVW.Params.SimTrapNorm
import PE.RingBTVW.SimKeys

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Lattices Matrix Family Fresh PE.BranchingProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {S t : ℕ}
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "cfg" => (config m (predicateBound S n))
local notation "ringS" => (ringAt m n)
local notation "k" => (digits m)
local notation "Coeff" => (Rg (degree m) (modulusBits m))
local notation "cols" => Fin (columns m)

/-- Authorization on every query word at a positive index is a length check of the rewritten
word followed by the Boolean evaluation of the same register stream used by KeyGen. -/
theorem authorized_iff_registers (hS : 0 < S) (x : Growing.Attribute n) (w₀ : List Bool) :
    PE.Authorized (U := Growing.univ S hS n) (linearUseParams n) (implementation S hS n) w₀ x ↔
      (TableFront.prep S n w₀).length ≤ predicateBound S n ∧
      let f := (RegisterExecution.decoded S n (TableFront.prep S n w₀)).predicate
      SLP.evalBool (inputBits x) f.1 f.2 = false := by
  rw [public_authorized hS _ rfl w₀ x]
  generalize hw' : TableFront.prep S n w₀ = w
  by_cases hw : w.length ≤ predicateBound S n
  case neg => simp [readPredicate,hw]
  have hw₀ : w₀.length ≤ predicateBound S n :=
    TableFront.length_le_of_prep_fits hS (hw'.symm ▸ hw)
  let f := (RegisterExecution.decoded S n w).predicate
  have len : f.1.length ≤ 3+n*(S*1020) := by
    change (RP.pred _ _).1.length ≤ _
    rw [RP.length_pred]
    exact (KeyFront.decodedRegisters_length S n w).le
  have ok : readPredicate S n w = some f := by
    simp only [readPredicate,ite_eq_left hw]
    change (some f).filter _ = _
    exact Option.filter_eq_some_iff.mpr ⟨rfl,decide_eq_true len⟩
  have fits : (encodeTuple [PE.paramsWord (Growing.univ S hS n) (linearUseParams n),
      w₀, Growing.encAttribute n x]).length ≤ evalBound S hS n := by
    simp only [Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,
      Tape.Prog.length_frame,List.length_nil,evalBound]
    have := Growing.attribute_length x
    omega
  have val := (read_sound ok).2 (inputBits x)
  rw [input_encoding] at val
  simp only [ok,Option.isSome_some, fits, hw, true_and]
  rw [val]
  rfl

theorem decoded_unauthorized (hS : 0 < S) (x : Growing.Attribute n) (w : List Bool)
    (hw : (TableFront.prep S n w).length ≤ predicateBound S n)
    (denied : ¬ PE.Authorized (U := Growing.univ S hS n) (linearUseParams n)
      (implementation S hS n) w x) :
    let f := (RegisterExecution.decoded S n (TableFront.prep S n w)).predicate
    SLP.evalBool (inputBits x) f.1 f.2 = true := by
  have h := fun bit => denied ((authorized_iff_registers hS x w).2 ⟨hw,bit⟩)
  simpa using h

/-- A hybrid with known binary matrices answers every bounded unauthorized query
by sampling once with the simulated trapdoor. The answer has the exact public key law. -/
theorem simulated_key_answer (hS : 0 < S) (x : Growing.Attribute n) (w : List Bool)
    (hw : (TableFront.prep S n w).length ≤ predicateBound S n)
    (denied : ¬ PE.Authorized (U := Growing.univ S hS n) (linearUseParams n)
      (implementation S hS n) w x)
    (pk : MPK ringS cols (TrapCol k)) (c₀ : Matrix (Fin 1) cols Coeff)
    (Rm : Input n → Matrix cols (Col k) Coeff)
    (W : (ringS).Attr × (ringS).ctBits.Index → Matrix cols (Col k) Coeff)
    (Ψ : Input n → Matrix (Fin 2) (Col k) Coeff)
    (hΨ : ∀ i, Ψ i = gswPK pk.B₀ c₀ * Rm i + bitR (R := Coeff) (inputBits x i) • (ringS).Γ.G)
    (hB : ∀ j, pk.Bj j = pk.B₀ * W j + bitsOf ringS Ψ j • (ringS).Γ₁.G)
    (hR : ∀ i a b, cnorm (Rm i a b) ≤ 1) (hW : ∀ j a b, cnorm (W j a b) ≤ 1) :
    let f := (RegisterExecution.decoded S n (TableFront.prep S n w)).predicate
    let M := simKeyMat (S := ringS) Rm (inputBits x) W Ψ pk.Bj f
    (keyLaw (cfg).Big (cfg).Small (cfg).hBig (cfg).dec pk (simTrap (Wt := TrapCol k) M)).map
      (fun o => (publicCodec n (digit_capacity m) cfg).enc pk ++ (keyEnc cfg).enc (keyOfOutput o)) =
      publicKeyAnswer S t pk w := by
  intro f M
  have bit : SLP.evalBool (inputBits x) f.1 f.2 = true := decoded_unauthorized hS x w hw denied
  have eval : ((ringS).circ f).eval (fun i => bitR (R := Coeff) (inputBits x i)) = 1 := by
    change (f.1.circuit f.2).eval _ = _
    rw [SLP.eval_circuit]
    simpa only [bitR,bit,ite_true,beq_self_eq_true,eq_self] using SLP.eval_bits (R := Coeff) (inputBits x) f.1 f.2
  have rel := keyMatrix_eq_sim (S := ringS) (ringSetting_fhatCorrect (digit_capacity m) (Input n))
    pk c₀ Rm (inputBits x) W Ψ hΨ hB f
  have scalar := congrArg (fun r : Coeff => pk.B₀ * M + r • (ringS).Γ₁.G) eval
  simp only [one_smul] at scalar
  have matrix : keyMatrix pk f = pk.B₀ * M + (ringS).Γ₁.G := rel.trans scalar
  have depth : SLP.depth f.1 f.2 ≤ scale m := by
    apply (RegisterExecution.decoded_depth S n _).trans
    have h := index_le m
    change 128*(3+n*(S*1020)) ≤ 128*scale m at h
    omega
  have shift := sim_shift_of_depth f depth
  have good : GoodTrap (S := ringS) (Wd := cols) (cfg).Big (cfg).Small (cfg).dec pk (keyMatrix pk f)
      (simTrap (Wt := TrapCol k) M) := by
    constructor
    · exact simTrap_public pk M _ matrix
    · intro y hy u
      have bounds := cnorm_simTrap_le_depth (Wt := TrapCol k) (digit_capacity m)
        Rm (inputBits x) W Ψ pk.Bj f hR hW ((cfg).dec u) (decomp_short m (predicateBound S n) u) (le_refl _)
      exact shifted_into_big m (predicateBound S n) hy (zabs_keyEquiv_le
        (fun i => (bounds.1 i).trans shift) (fun i => (bounds.2 i).trans shift))
  exact (congrArg (PMF.map _) (keyLaw_eq_ideal (S := ringS) (cfg).Big (cfg).Small (cfg).hBig
    (cfg).dec (decomp_ok m (predicateBound S n)) pk _ _ good)).trans (by simp only [publicKeyAnswer,ite_eq_left hw]; rfl)

end AdvancedEncryption.RingBTVW.LayerProgram
