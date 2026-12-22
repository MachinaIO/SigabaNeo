import PE.ExpLUT.Practical.CircuitKeyLDL
import PE.ExpLUT.Practical.FiniteInstances

/-! Check the Q64 root-table interface for the actual three profiles.
The capacity parameter is purely numeric. It does not mention gates,
implementability or any success or positivity test on the input trapdoor. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FixedPoint
open scoped ComplexConjugate
variable {a b : S → ℝ} {x y : S → ℂ}
open SpectralSampler PreimageSampling
variable {p : Params} {P : Profile p}

def Grid (a : ℝ) := ∃ z, decode 64 z = a
def OnGrid (x : ℂ) := Grid x.re ∧ Grid x.im
def Roots (P : Profile p) := ∀ j i, OnGrid (P.roots j i)
theorem gridQ (a : ℝ) : Grid (quantize 64 a) := ⟨_,rfl⟩
theorem gridZero : Grid 0 := ⟨0,by simp [decode]⟩
theorem gridOne : Grid 1 := ⟨2^64,by norm_num [decode]⟩
theorem Grid.add {a b : ℝ} (h : Grid a) (l : Grid b) : Grid (a+b) := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := l; exact ⟨_,add_exact _ _ _⟩
theorem Grid.sub {a b : ℝ} (h : Grid a) (l : Grid b) : Grid (a-b) := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := l; exact ⟨_,sub_exact _ _ _⟩
theorem Grid.neg {a : ℝ} (h : Grid a) : Grid (-a) := by simpa using gridZero.sub h
theorem gridRoot (a : ℝ) : Grid (root 64 a) := ⟨_,rfl⟩

open ConcreteSpectral in
theorem rootTable (p : Params) (d : ℕ) (j i : Fin p.n) :
    OnGrid (FinitePE.quantizedRoots p d j i) := by
  have pow (n : ℕ) (z : ℂ) : OnGrid (power n z) := by
    cases n
    · exact ⟨gridOne,gridZero⟩
    · exact ⟨(gridQ _).sub (gridQ _),(gridQ _).add (gridQ _)⟩
  have rot (z : ℂ) (h : OnGrid z) (n : ℕ) : OnGrid (Complex.I^n*z) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      simpa [OnGrid] using And.intro ih.2.neg ih.1
  exact rot _ (pow _ _) _

theorem smallRoots : Roots FinitePE.smallProfile := rootTable _ 3
theorem noisyRoots : Roots FinitePE.noisyProfile := rootTable _ 3
theorem calendarRoots : Roots FinitePE.calendarProfile := rootTable _ 14

theorem gridBase (hb : bits P = 64) : Grid (base P) := by
  unfold base square; rw [hb]; exact (gridQ _).sub (gridQ _)
theorem gridAlpha (hb : bits P = 64) : Grid (alpha P) := by
  unfold alpha square; rw [hb]; exact (gridQ _).add (gridQ _)

def assembled (P : Profile p) (T : Trap p) (j : Fin p.n) :=
  LDL.assemble 64 (base P) (alpha P) (block ⟨0,T,0⟩ P j)

def Constants (P : Profile p) (k : ℕ) : Prop :=
  ∀ a ∈ [base P,alpha P,cross P,bottomRoot P], (raw a).natAbs.size ≤ k

structure Static (P : Profile p) (k : ℕ) : Prop where
  precision : bits P = 64
  grid : P.grid = 48
  roots : Roots P
  one : 65 ≤ k
  modulus : SetupNet.small p ≤ k
  seed : 2*P.seedCut+1 ≤ 2^k
  coeff : Constants P k
  rot : ∀ j i, height (P.roots j i) ≤ k
  sigma : CDT.shift (Noise.params ⟨p.sigma,fun _ => 0,some p.keyCutoff⟩) ≤ k
  rounding : CDT.shift ⟨0,⌊(P.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊,fun _ => 0⟩ ≤ k
  digit : ∀ e, CDT.shift ⟨0,BlockSampler.gadgetSigma P e,fun _ => 0⟩ ≤ k

structure Limits (P : Profile p) (k : ℕ) extends Static P k where
  trail : ∀ T j, peak (assembled P T j) ≤ k

theorem rStatic {x : ℝ} (g : Grid x) (l : (raw x).natAbs.size ≤ k) :
    RealW k G (fun _ => x) := by
  obtain ⟨z,rfl⟩ := g
  rw [raw_decode] at l
  exact ⟨_,iconst z (Nat.size_le.mp l),fun _ => rfl⟩

theorem rotNet (L : Static P k) (j i : Fin p.n) : C k G (fun _ => P.roots j i) :=
  ⟨rStatic (L.roots j i).1 (max_le_iff.mp (L.rot j i)).1,
    rStatic (L.roots j i).2 (max_le_iff.mp (L.rot j i)).2⟩

end
end ExpLUTSaved.KeyNet
