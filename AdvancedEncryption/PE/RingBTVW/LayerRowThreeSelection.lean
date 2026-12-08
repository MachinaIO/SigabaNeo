import PE.RingBTVW.LayerRowSelection

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => parameterIndex S n
local notation "par" => config m (predicateBound S n)
local notation "ringS" => ringAt m n
local notation "Coeff" => Rg (degree m) (modulusBits m)
local notation "d" => Fin (Conf.d par)
local notation "k" => digits m
local notation "small" => Matrix (Fin 1) (Fresh.Col k) Coeff
local notation "wide" => Matrix (Fin 1) d Coeff

/-- Conditional on the third hybrid's two input rows, only a normal-form noise
sample and the remaining public fields are needed before the fifth selector. -/
noncomputable def normalRows (ab : small × small) : PMF (Pub d Coeff k × Pub d Coeff k) := do
  let B ← PMF.uniformOfFintype wide
  let p ← PMF.uniformOfFintype Coeff
  let σ ← χR par
  let e₀ ← rowLaw (χR par) d
  let ea ← rowLaw (χR par) (Fresh.Col k)
  let ez ← rowLaw (χR par) (Fresh.Col k)
  let ep ← χR par
  let z := (ringS).Γ₁.G - ab.2
  pure ((B,ab.1,z,p),(-(Fresh.scalar σ*B)+e₀,-(Fresh.scalar σ*ab.1)+ea,-(Fresh.scalar σ*z)+ez,-(σ*p)+ep))

theorem selectThree_normalRows (ab : small × small) (x : Growing.Attribute n) :
    selectThree S t ab x = (normalRows S t ab).bind (fun i => selectFive S t i x) := by
  unfold selectThree normalRows selectFive Encryption.rest lawRestNF
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind,PMF.pure_bind]
  conv_lhs => enter [2, y0]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4, 2, y5]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4, 2, y5, 2, y6, 2, y7]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4, 2, y5, 2, y6]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4, 2, y5]; rw [PMF.bind_comm]
  conv_lhs => enter [2, y0, 2, y1, 2, y2, 2, y3, 2, y4, 2, y5, 2, y6]; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun B => ?_)
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  refine congrArg (PMF.bind _) (funext fun e0 => ?_)
  refine congrArg (PMF.bind _) (funext fun ea => ?_)
  refine congrArg (PMF.bind _) (funext fun ez => ?_)
  refine congrArg (PMF.bind _) (funext fun ep => ?_)
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  refine congrArg (PMF.bind _) (funext fun rm => ?_)
  refine congrArg (PMF.bind _) (funext fun ej => ?_)
  let z := (ringS).Γ₁.G - ab.2
  let rest : Rest ringS d (TrapCol k) := (u-σ,e0,trapRowU' σ ea ez,rm,ep)
  have affine : Fresh.scalar (u-σ)*B + e0 = Fresh.scalar u*B + (-(Fresh.scalar σ*B)+e0) := by
    apply Matrix.ext; intro i col
    simp [Fresh.scalar,Matrix.mul_apply,sub_mul]
    ring
  have gsw : gswOf (S := ringS) B (inputBits x) (coinsOf rest ej) =
      fun i => gswPK B (Fresh.scalar u*B + (-(Fresh.scalar σ*B)+e0)) * rm i +
        bitR (R := Coeff) (inputBits x i) • (ringS).Γ.G := by
    funext i
    simp only [gswOf,coinsOf,rest,affine]
  dsimp only [fiveOutput, Prod.fst, Prod.snd]
  refine congrArg PMF.pure (Prod.ext (Prod.ext ?_ ?_) ?_)
  · apply congrArg (fun f => RingBTVW.MPK.mk B (toB₁ ringS ab) f p)
    funext j
    simp only [bjOf,of_hashCols]
    rw [show gswOf (S := ringS) B (inputBits x) (coinsOf _ ej) = _ from gsw]
    rfl
  · have trap : Fresh.scalar (u-σ) * toB₁ ringS ab + trapRowU' σ ea ez =
        Matrix.of (fun (_ : Fin 1) (col : TrapCol k) => match col with
          | .inl _ => u
          | .inr (.inl c) => (Fresh.scalar u*ab.1 + (-(Fresh.scalar σ*ab.1)+ea)) 0 c
          | .inr (.inr c) => (Fresh.scalar u*z + (-(Fresh.scalar σ*z)+ez)) 0 c) := by
      apply Matrix.ext; intro i col
      fin_cases i
      rcases col with j | j | j <;>
        simp [toB₁,trapRowU,trapRowU',Fresh.scalar,Matrix.mul_apply,z,sub_mul] <;> ring
    have kap : (u-σ)*p + ep + 0 = u*p + (-(σ*p)+ep) + 0 := by ring
    change RingBTVW.Ciphertext.mk (gswOf (S := ringS) B (inputBits x) (coinsOf rest ej))
      (Fresh.scalar (u-σ)*B+e0) (Fresh.scalar (u-σ)*toB₁ ringS ab+trapRowU' σ ea ez)
      (fun j => (Fresh.scalar (u-σ)*B+e0)*wMat w j+ej j) ((u-σ)*p+ep+0) = _
    rw [gsw,affine,trap,kap]
    rfl
  · exact congrArg₂ (fun c f => KeyWitness.mk x c rm (wMat w) f) affine gsw

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three
