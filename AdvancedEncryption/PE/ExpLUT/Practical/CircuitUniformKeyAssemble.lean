import PE.ExpLUT.Practical.CircuitUniformKeyTarget

/-! The final centered cutoff and the anchor permutation are physical gates. -/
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
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}

abbrev KeyW (p : Params) := Vec (S := S) p.keyLength (Narrow p)
def sKey : Stable (S := S) (KeyW p) := sv _ (sv _ sz)

def flatten {y : S → Column p} (a : Col p G y) :
    Vec p.mB (Narrow p) G (fun t => Fin.addCases (y t).1 (y t).2) := by
  intro i
  change Fin (p.mBar+p.tau) at i
  cases i using Fin.addCases with
  | left j => simpa using a.1 j
  | right j => simpa using a.2 j

def coeffCheck (k : ℕ) := fromMod k+(k+2)*5+(k+2)*4+1
def checkCost (p : Params) (n : ℕ) := n*(p.n*coeffCheck (small p)+p.n)+n
def assembleCost (p : Params) := p.keyLength*(0+autCost p.n (small p))
def checkedCost (p : Params) := assembleCost p+checkCost p p.keyLength

def every {b : S → Fin n → Bool}
    (a : ∀ i, Calc G u Known (fun t => b t i)) :
    Calc G (n*u+n) Known (fun t => decide (∀ i, b t i)) := by
  apply (Calc.vec sk (f := b) a).thenDo
  intro D _ y
  exact allFlags (a := b) y

include h
theorem cutoff_lt : p.keyCutoff < 2^(SetupNet.small p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := h.alg
  exact lt_of_lt_of_le (by omega : p.keyCutoff < p.q) h.qBits

def valueCheck {x : S → ZMod p.q} (a : Z G x) :
    Calc G (coeffCheck (small p)) Known (fun t => decide ((x t).valMinAbs.natAbs ≤ p.keyCutoff)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  intro D e
  obtain ⟨_,r,y⟩ := centerI h.qBits a D e
  obtain ⟨_,s,v⟩ := Net.add y.pos y.neg (y.p.add y.nbound)
  obtain ⟨_,l,w⟩ := less (wc p.keyCutoff) v ((show Net.Fits (fun _ : S => p.keyCutoff)
    (small p) from fun _ => cutoff_lt h).pad (by unfold SetupNet.small; omega)) (y.p.add y.nbound)
  obtain ⟨_,u,b⟩ := gate w (kc false) (fun i _ => !i)
  refine ⟨_,((r.seq s).seq l).seq u,?_⟩
  convert b using 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def cutoffNet {x : S → Fin n → R p} (a : Vec n (Narrow p) G x) :
    Calc G (checkCost p n) Known
      (fun t => decide (∀ j i, (x t j i).valMinAbs.natAbs ≤ p.keyCutoff)) := by
  have w := every (b := fun t j => decide (∀ i, (x t j i).valMinAbs.natAbs ≤ p.keyCutoff))
    (u := p.n*coeffCheck (small p)+p.n) (G := G) (fun j => by
      simpa only [decide_eq_true_eq] using every
        (b := fun t i => decide ((x t j i).valMinAbs.natAbs ≤ p.keyCutoff))
        (fun i => valueCheck h (a j i)))
  simp only [decide_eq_true_eq] at w
  exact w

variable {B : S → Fin p.W → Column p}
def assembleNet (x : KeyW p G X) (a : Vec p.W (Col p) G B) :
    Calc G (assembleCost p) (KeyW p) (fun t => assemble (X t) (B t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply Calc.vec (sv _ sz)
  intro j
  by_cases l : j.val/p.mB < p.W
  · simp only [assemble,dite_eq_left l]
    exact pAut h.qBits (atDefault (flatten (a ⟨_,l⟩)) _) _
  simp only [assemble,dite_eq_right l]
  exact (available (x j)).pad (Nat.zero_le _)

def checkedNet (x : KeyW p G X) (a : Vec p.W (Col p) G B) :
    Build G (checkedCost p) (KeyW p) (fun t => checkedKey (X t) (B t)) := by
  obtain ⟨_,r,y⟩ := assembleNet h x a G (Sub.refl _)
  obtain ⟨_,s,w⟩ := cutoffNet h y _ (Sub.refl _)
  refine ⟨_,r.seq s,?_,_,sKey s.sub y,?_⟩
  · convert w using 1
    funext t
    simp only [checkedKey]
    split <;> simp [*]
  intro t
  simp only [checkedKey]
  split <;> simp

end
end ExpLUTSaved.Uniform.KeyNet
