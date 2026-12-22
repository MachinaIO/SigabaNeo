import PE.ExpLUT.Practical.CircuitUniformKeyTransform
import PE.ExpLUT.Practical.CircuitUniformKeySample

/-! Signed gadget residuals, truncated conditional centers, and digit
completion. All coefficients and previous draws are runtime wires. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

def DrawW (p : Params) (m : ℕ) (G : Ctx S) (Y : S → Draws p) :=
  (∀ i j, I m G (fun t => (Y t).t i j)) ×'
    ∀ i l j, I m G (fun t => (Y t).a i l j)
def sd : Stable (S := S) (DrawW p m) :=
  fun _ _ e _ w => ⟨fun i j => sti e (w.1 i j),fun i l j => sti e (w.2 i l j)⟩

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)

def resCost (p : Params) (k : ℕ) := SetupNet.small p*modStep k
def mulWeight (k m : ℕ) := 0+0+mulI k m
def liftWidth (k m : ℕ) := max k (k+m)+1
def liftCost (p : Params) (k m : ℕ) := resCost p k+mulWeight k m+addI (max k (k+m))
def remMax (p : Params) (k m : ℕ) := max (liftWidth k m) (k+m+p.digitsPerLimb)
def remWidth (p : Params) (k m : ℕ) := remMax p k m+1
def remCost (p : Params) (k m : ℕ) := liftCost p k m+
  sumI p.digitsPerLimb (k+m) (mulWeight k m)+addI (remMax p k m)

include h L
theorem limb (i : Tower p) : 0 < p.qPrimes.get i ∧ p.qPrimes.get i < 2^k := by
  have a := h.alg.2.1.2.2.2.2.2.2 _ (List.mem_append_left _ (List.get_mem _ i))
  exact ⟨a.1.pos,a.2.1.trans_le (Nat.pow_le_pow_right (by decide) (h.limb.trans
    (le_trans (by decide) L.one)))⟩

def residueI (v : Narrow p G V) (i : Tower p) (j : Fin p.n) :
    IP G (resCost p k) k (fun t => (((V t j).val : ZMod (p.qPrimes.get i)).val : ℤ)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have l := limb h L i
  let : NeZero (p.qPrimes.get i) := ⟨l.1.ne'⟩
  intro D e
  obtain ⟨_,r,w⟩ := RingNet.cast l.2.le (sz e (v j)) (zfit (fun t => V t j) h.qBits)
  exact ⟨_,r,iNat w (zfit _ l.2.le)⟩

def liftI (v : Narrow p G V) (w : DrawW p m G Y) (i : Tower p) (j : Fin p.n) :
    IP G (liftCost p k m) (liftWidth k m) (fun t => liftValue (V t) (Y t) i j) :=
  iAdd (residueI h L v i j)
    (iMul (ic (p.qPrimes.get i) (by rw [Int.natAbs_natCast]; exact (limb h L i).2)) (iv (w.1 i j)))

def residual (y : R p) (d : Draws p) (i : Tower p) (j : Fin p.n) :=
  liftValue y d i j - ∑ b : Place p, (p.betaG : ℤ)^b.val * d.a i b j

include W
omit h L in
def powerI (j : Place p) : IP G 0 k (fun _ => (p.betaG : ℤ)^j.val) :=
  ic _ (by rw [Int.natAbs_pow,Int.natAbs_natCast]; exact (W j).1)

def remI (v : Narrow p G V) (w : DrawW p m G Y) (i : Tower p) (j : Fin p.n) :
    IP G (remCost p k m) (remWidth p k m) (fun t => residual (V t) (Y t) i j) := by
  unfold residual
  apply iSub (liftI h L v w i j)
  apply iVecSum
  intro l
  exact iMul (powerI W l) (iv (w.2 i l j))

def digitWidth (p : Params) (k m : ℕ) := max m (remWidth p k m)+1
def digitCost (p : Params) (k m : ℕ) := 0+remCost p k m+addI (max m (remWidth p k m))
def finishI (v : Narrow p G V) (w : DrawW p m G Y)
    (i : Tower p) (l : Place p) (j : Fin p.n) :
    IP G (digitCost p k m) (digitWidth p k m) (fun t => finishDigit (V t) (Y t) i l j) := by
  unfold finishDigit
  apply iAdd (iv (w.2 i l j))
  by_cases e : l.val = 0
  · simp only [ite_eq_left e]; exact remI h L W v w i j
  simp only [ite_eq_right e]
  exact (ic 0 (Nat.two_pow_pos _)).pad (Nat.zero_le _)

def digitsCost (p : Params) (k m : ℕ) :=
  p.tau*(p.n*(digitCost p k m+toMod (digitWidth p k m) (SetupNet.small p)))
def digitsNet (v : Narrow p G V) (w : DrawW p m G Y) (hp : p.AlgOK) :
    Calc G (digitsCost p k m) (Vec p.tau (Narrow p)) (fun t => finish hp (V t) (Y t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply Calc.vec (sv _ sz)
  intro i
  apply Calc.vec sz
  intro j
  exact castI h.qBits (finishI h L W v w ((layout hp).symm i).1 ((layout hp).symm i).2 j)

def stepWidth (p : Params) (k m : ℕ) := max (64+(remWidth p k m+k)) k
def firstWidth (k : ℕ) := max (64+k) k
def centerG (p : Params) (k m : ℕ) :=
  resCost p k+0+quoI (firstWidth k)+
    ((remCost p k m+0+mulI (remWidth p k m) k)+0+quoI (stepWidth p k m))

def gpvCenter (v : Narrow p G V) (w : DrawW p m G Y) (e : GPV.Event p) :
    IP G (centerG p k m) (stepWidth p k m) (fun t => GPV.center (V t) 64 e (Y t)) := by
  obtain ⟨i,j,l⟩ := e
  by_cases hl : l.val = 0
  · simp only [GPV.center,ite_eq_left hl]
    have a := iDiv (iLeft (negI (residueI h L v i j)) 64)
      (ic (p.qPrimes.get i) (by rw [Int.natAbs_natCast]; exact (limb h L i).2))
    exact (extendI a (by unfold stepWidth; omega)).pad (Nat.le_add_right _ _)
  simp only [GPV.center,ite_eq_right hl]
  exact (iDiv (iLeft (iMul (remI h L W v w i j) (powerI W l)) 64)
    (ic (GPV.normSq p l.val) (by rw [Int.natAbs_natCast]; exact (W l).2))).pad
      (Nat.le_add_left _ _)

end
end ExpLUTSaved.Uniform.KeyNet
