import PE.ExpLUT.Practical.CircuitUniformEvaluate

/-! Compute all blocks of the extended row, the phase, and the final
threshold bit. Both evaluations use the input program and public key. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

variable {K : S → PK p} {C : S → CT p} {A : S → Pair p} {F : S → BP p}
variable {V : S → Key p}

def subP (p : Params) := p.n*subCost (small p)
def extendCost (p : Params) :=
  let a := autCost p.n (small p)
  (0+downP p+(0+downP p)+subP p+a) +
  (0+0+subP p+a+0+plusP p) + (dcP p+dcP p+subP p+a) + (0+0+subP p)
def phaseCost (p : Params) := (0+0+subP p)+sumP p p.keyLength
  (extendCost p+0+timesP p)+subP p
def thresholdCost (k : ℕ) := (k+2)*4 + (k+2)*4 + 1
def decryptCost (p : Params) :=
  evalCost p+evalCost p+(phaseCost p+thresholdCost (small p))

def zeroCT : CipherW p G (fun _ => 0) :=
  ⟨fun _ _ => zc _,fun _ => zc _,fun _ _ => zc _,fun _ _ => zc _,
    fun _ _ => zc _,fun _ _ => zc _⟩

def threshold [NeZero q] (hq : q ≤ 2^k) {z : S → ZMod q} (w : Z G z) :
    Σ H, Plan G H (thresholdCost k) ×' Known H (fun t => decodeZMod q (z t)) := by
  have b : 2^(k+2) = 2^k*4 := by rw [pow_add]; rfl
  have hq0 := NeZero.pos q
  have a : Net.Fits (fun t => 2^2*(z t).val) (k+2) :=
    fun t => by have := ZMod.val_lt (z t); dsimp; omega
  obtain ⟨_,r,x⟩ := less (Word.shl w 2) (wc q) a (fun _ => by omega)
  obtain ⟨_,s,y⟩ := less (wc (3*q)) ((Word.shl w 2).up r) (fun _ => by omega) a
  obtain ⟨_,d,v⟩ := gate (x.up s) y (fun i j => !(i || j))
  refine ⟨_,(r.seq s).seq d,?_⟩
  convert v using 1
  funext t
  have := ZMod.val_lt (z t)
  unfold decodeZMod
  rw [ZMod.valMinAbs_def_pos]
  split
  · rw [abs_of_nonneg (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  · rw [abs_of_nonpos (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

include h
def extendedNet (k : PublicW p G K) (c : CipherW p G C)
    (a : Stored p G (fun t => evaluate (K t) (C t) (F t)))
    (b : Stored p G (fun t => evaluate (K t) 0 (F t))) (i : Fin p.keyLength) :
    PolyPlan G (extendCost p) (fun t => extended (K t) (F t) (C t) i) := by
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
    (a : Stored p G (fun t => evaluate (K t) (C t) (F t)))
    (b : Stored p G (fun t => evaluate (K t) 0 (F t))) :
    PolyPlan G (phaseCost p) (fun t => (phase (K t) (F t) (V t) (C t)).coeffs) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [phase,Negacyclic.coeffs_sub,Negacyclic.coeffs_sum,Negacyclic.coeffs_mul]
  apply pSub h.qBits (pSub h.qBits (available c.2.1) (available (k.2.1 1)))
  apply pSum h
  intro j
  exact pMul h.qBits (extendedNet h k c a b j) (available (v j))

def decryptNet (k : PublicW p G K) (c : CipherW p G C)
    (v : Vec p.keyLength (Narrow p) G V) (w : Program p G F) :
    Calc G (decryptCost p) Known (fun t => decrypt h (K t) (F t) (V t) (C t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply ((evaluateNet h k c w).both (evaluateNet h k zeroCT w) stableStored).thenDo
  intro D g y
  obtain ⟨_,r,x⟩ := phaseNet h ((publicParser h).stable g k) ((cipherParser h).stable g c)
    (sv _ (sv _ sz) g v) y.1 y.2 D (Sub.refl _)
  obtain ⟨_,s,b⟩ := threshold h.qBits (x ⟨0,h.hn⟩)
  exact ⟨_,r.seq s,b⟩

end
end ExpLUTSaved.Uniform.DecNet
