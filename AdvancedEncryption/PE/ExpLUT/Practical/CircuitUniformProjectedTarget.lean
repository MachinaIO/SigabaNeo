import PE.ExpLUT.Practical.CircuitUniformFinal
/-! The target can be computed directly from the public projection.
No branching program is needed in the sampler or its retry loop. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

def matrix (K : PK p) (A : Pair p) : KeySystem p :=
  let S := system (toPublic K)
  let start := p.keyLength - m p
  { S with matrix := fun i j =>
      if j.val < start then S.matrix i j else
      if i.val = 0 then A.1 0 (j.val-start) else 0 }

def target (K : PK p) (T : Trap p) (A : Pair p) (v : Key p) (i : Fin p.W) : Input p :=
  let M := matrix K A
  let u := M.target i - ∑ j : Fin p.keyLength,
    if j.val < p.W*p.mB then 0 else negacyclicMul (M.matrix i j) (v j)
  ⟨fun j => down p (atD (K.1 0) j), T, autCoeffs p.n (group p (p.W-i.val)) u⟩

theorem matrix_pack (K : PK p) (A : Pair p) : matrix K (expandBox (pack A)) = matrix K A := by
  unfold matrix
  dsimp only
  congr 1
  funext i j
  have l : j.val-(p.keyLength-m p) < cols p := by have := j.isLt; unfold cols; omega
  have b : 0 < rowsN p := by unfold rowsN; omega
  rw [(same_pack A).top _ _ b l]

theorem real_target (K : PK p) (T : Trap p) (F : ProgramAt p t) (v : Key p) (i : Fin p.W) :
    convertInput (target K T (expandBox (images F K 0).2.2) v i) t =
      FinitePE.target (p := atDepth p t) K T F v i := by
  let A : Pair p := evaluate (p := atDepth p t) K 0 F
  change convertInput (target K T (expandBox (pack A)) v i) t = _
  unfold target
  rw [matrix_pack]
  rfl

variable {K : S → PK p} {T : S → Trap p} {F : S → Pair p} {X : S → Key p}

include h
def entryNet (a : PublicW p G K)
    (b : Stored p G F)
    (i : Fin p.W) (c : Fin p.keyLength) (z : ¬ c.val < p.W*p.mB) :
    PolyPlan G (mEntryCost p) (fun t => (matrix (K t) (F t)).matrix i c) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let j := c.val-p.W*p.mB
  let d := j-p.W*p.helperIndices.length*FinitePE.m p
  let u := d-p.W*p.mc*p.tau
  by_cases l : c.val < p.keyLength-FinitePE.m p
  · simp only [matrix,ite_eq_left l,system,← (show FinitePE.m p = 2*p.tau from rfl),ite_eq_right z]
    by_cases r : j < p.W*p.helperIndices.length*FinitePE.m p
    · unfold j at r
      simp only [ite_eq_left r]
      by_cases y : i.val = j/(p.helperIndices.length*FinitePE.m p)
      · unfold j at y
        simp only [ite_eq_left y]
        exact (pSub h.qBits (pAut h.qBits (helperKey a _ 0 _) _) (constant _)).pad
          (by unfold mEntryCost subP SetupNet.small; omega)
      unfold j at y
      simp only [ite_eq_right y]
      exact (constant _).pad (Nat.zero_le _)
    unfold j at r
    simp only [ite_eq_right r]
    by_cases s : d < p.W*p.mc*p.tau
    · unfold d j at s
      simp only [ite_eq_left s]
      by_cases y : i.val = d/(p.mc*p.tau)
      · unfold d j at y
        simp only [ite_eq_left y]
        exact (pAut h.qBits (pDc h (atDefault (a.1 0) _) _) _).pad
          (by unfold mEntryCost SetupNet.small; omega)
      unfold d j at y
      simp only [ite_eq_right y]
      exact (constant _).pad (Nat.zero_le _)
    unfold d j at s
    have y : u < p.W := by unfold u d j; have := layout p; omega
    unfold u d j at y
    simp only [ite_eq_right s,ite_eq_left y]
    exact (constant _).pad (Nat.zero_le _)
  simp only [matrix,ite_eq_right l]
  by_cases y : i.val = 0
  · simp only [ite_eq_left y]
    exact (b.top (r := 0) (j := c.val-(p.keyLength-FinitePE.m p))
      (by unfold rowsN; omega) (by unfold cols; omega)).pad (Nat.zero_le _)
  simp only [ite_eq_right y]
  exact (constant _).pad (Nat.zero_le _)

def targetNet (a : PublicW p G K) (t : TrapW p G T)
    (b : Stored p G F)
    (x : Vec p.keyLength (Narrow p) G X) (i : Fin p.W) :
    Calc G (targetCost p) (InputW p) (fun s => target (K s) (T s) (F s) (X s) i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have left : Calc G (p.mBar*(0+downP p)) (Vec p.mBar (Narrow p))
      (fun s j => down p (atD ((K s).1 0) j)) :=
    Calc.vec (sv _ sz) fun j => pDown h (atDefault (a.1 0) _)
  have right : PolyPlan G (goalCost p) (fun s => (target (K s) (T s) (F s) (X s) i).u) := by
    simp only [target]
    apply pAut h.qBits
    apply pSub h.qBits
    · simp only [matrix,system]
      by_cases l : i.val = 0
      · simp only [ite_eq_left l]
        exact available (a.2.1 0)
      simp only [ite_eq_right l]
      exact constant _
    apply pSum h
    intro j
    by_cases y : j.val < p.W*p.mB
    · simp only [ite_eq_left y]
      exact (constant _).pad (Nat.zero_le _)
    simp only [ite_eq_right y]
    exact pMul h.qBits (entryNet h a b i j y) (available (x j))
  intro D e
  obtain ⟨_,r,w⟩ := left D e
  obtain ⟨_,s,v⟩ := right _ (e.trans r.sub)
  exact ⟨_,r.seq s,sv _ (sv _ sz) s.sub w,sv _ (sv _ (sv _ sz)) (e.trans (r.seq s).sub) t,v⟩

end EndKey
end ExpLUTSaved.Uniform.Depth
