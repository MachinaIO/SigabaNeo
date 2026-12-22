import PE.ExpLUT.Practical.CircuitUniformProject

/-! Decryption from the two materialized projections. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace Final
open ExpLUTSaved.Uniform.SetupNet (small)
variable {K : S → PK p} {C : S → CT p} {A B : S → Pair p} {V : S → Key p}

noncomputable section
def extended (K : PK p) (A B : Pair p) (C : CT p) (c : Fin p.keyLength) : R p :=
  let h := p.helperIndices.length
  let j := c.val - p.W*p.mB
  let d := j - p.W*h*m p
  let u := d - p.W*p.mc*p.tau
  if c.val < p.W*p.mB then
    autCoeffs p.n (group p (c.val/p.mB))
      (down p (atD C.1 (c.val%p.mB)) - down p (atD (K.1 1) (c.val%p.mB)))
  else if j < p.W*h*m p then
    autCoeffs p.n (group p (j/(h*m p))) (atD C.2.2.2.1 (j%(h*m p)) -
      atD (K.2.2.2.1 1) (j%(h*m p))) + gad p 1 (j%m p)
  else if d < p.W*p.mc*p.tau then
    let i := d/p.tau%p.mc
    autCoeffs p.n (group p (d/(p.mc*p.tau)))
      (dc p (atD C.1 i) (d%p.tau) - dc p (atD (K.1 1) i) (d%p.tau))
  else if u < p.W then 0
  else A.2 (u-p.W) - B.1 1 (u-p.W)

def phase (K : PK p) (A B : Pair p) (k : Key p) (C : CT p) : RingOf p :=
  Negacyclic.ofCoeffs C.2.1 - Negacyclic.ofCoeffs (K.2.1 1) -
    ∑ j, Negacyclic.ofCoeffs (extended K A B C j) * Negacyclic.ofCoeffs (k j)

def decrypt (H : FinitePE.Fits p) (K : PK p) (A B : Pair p) (k : Key p) (C : CT p) :=
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  decodeBit H.hn (phase K A B k C)

end

include h
def extendedNet (k : PublicW p G K) (c : CipherW p G C)
    (a : Stored p G A)
    (b : Stored p G B) (i : Fin p.keyLength) :
    PolyPlan G (extendCost p) (fun t => extended (K t) (A t) (B t) (C t) i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let j := i.val - p.W*p.mB
  let d := j - p.W*p.helperIndices.length*m p
  let u := d - p.W*p.mc*p.tau
  by_cases z : i.val < p.W*p.mB
  · simp only [extended,ite_eq_left z]
    exact (pAut h.qBits (pSub h.qBits (pDown h (atDefault c.1 _))
      (pDown h (atDefault (k.1 1) _))) _).pad (by dsimp only [extendCost,subP,plusP,SetupNet.small]; omega)
  by_cases y : j < p.W*p.helperIndices.length*m p
  · unfold j at y
    simp only [extended,ite_eq_right z,ite_eq_left y]
    exact (pAdd h.qBits (pAut h.qBits (pSub h.qBits (atDefault c.2.2.2.1 _)
      (atDefault (k.2.2.2.1 1) _)) _) (constant _)).pad (by dsimp only [extendCost,subP,plusP,SetupNet.small]; omega)
  unfold j at y
  by_cases r : d < p.W*p.mc*p.tau
  · unfold d j at r
    simp only [extended,ite_eq_right z,ite_eq_right y,ite_eq_left r]
    exact (pAut h.qBits (pSub h.qBits (pDc h (atDefault c.1 _) _)
      (pDc h (atDefault (k.1 1) _) _)) _).pad (by dsimp only [extendCost,subP,plusP,SetupNet.small]; omega)
  unfold d j at r
  by_cases s : u < p.W
  · unfold u d j at s
    simp only [extended,ite_eq_right z,ite_eq_right y,ite_eq_right r,ite_eq_left s]
    exact (constant _).pad (Nat.zero_le _)
  unfold u d j at s
  simp only [extended,ite_eq_right z,ite_eq_right y,ite_eq_right r,ite_eq_right s]
  have l : u-p.W < cols p := by
    have := i.isLt
    unfold u d j cols; omega
  have t : 1 < rowsN p := by unfold rowsN; omega
  exact (pSub h.qBits (a.low l) (b.top t l)).pad (by dsimp only [extendCost,subP,plusP,SetupNet.small]; omega)

def phaseNet (k : PublicW p G K) (c : CipherW p G C) (v : Vec p.keyLength (Narrow p) G V)
    (a : Stored p G A)
    (b : Stored p G B) :
    PolyPlan G (phaseCost p) (fun t => (phase (K t) (A t) (B t) (V t) (C t)).coeffs) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [phase,Negacyclic.coeffs_sub,Negacyclic.coeffs_sum,Negacyclic.coeffs_mul]
  apply pSub h.qBits (pSub h.qBits (available c.2.1) (available (k.2.1 1)))
  apply pSum h
  intro j
  exact pMul h.qBits (extendedNet h k c a b j) (available (v j))

def planFee (p : Params) := phaseCost p + thresholdCost (small p)
def decryptNet (k : PublicW p G K) (c : CipherW p G C)
    (v : Vec p.keyLength (Narrow p) G V) (a : Stored p G A) (b : Stored p G B) :
    Σ H, Plan G H (planFee p) ×' Known H (fun t => decrypt h (K t) (A t) (B t) (V t) (C t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  obtain ⟨_,r,x⟩ := phaseNet h k c v a b G (Sub.refl _)
  obtain ⟨_,s,y⟩ := threshold h.qBits (x ⟨0,h.hn⟩)
  exact ⟨_,r.seq s,y⟩

omit h in
theorem extended_pack (K : PK p) (C : CT p) (A B : Pair p) (i : Fin p.keyLength) :
    extended K (expandBox (pack A)) (expandBox (pack B)) C i = extended K A B C i := by
  let u := i.val-p.W*p.mB-p.W*p.helperIndices.length*FinitePE.m p-p.W*p.mc*p.tau-p.W
  have l : u < cols p := by have := i.isLt; unfold u cols; omega
  have t : 1 < rowsN p := by unfold rowsN; omega
  unfold u at l
  simp only [extended,(same_pack A).low _ l,(same_pack B).top _ _ t l]

theorem decrypt_pack (K : PK p) (C : CT p) (A B : Pair p) (k : Key p) :
    decrypt h K (expandBox (pack A)) (expandBox (pack B)) k C = decrypt h K A B k C := by
  simp only [decrypt,phase,extended_pack]

end Final
end ExpLUTSaved.Uniform.Depth
