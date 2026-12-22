import PE.ExpLUT.Practical.CircuitKeySpectral

/-! A sufficient width computed entirely from public profile parameters.
No maximization over master keys or test for successful LDL is needed.
The conservative multiplier 3^mBar is bounded under the platform caps
of Fits. The smaller Limits interface remains available independently. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

theorem realWidth {a : S → ℝ} (w : RealW k G a) (t : S) :
    (raw (a t)).natAbs.size ≤ k := by
  obtain ⟨z,b,e⟩ := w
  rw [←e,raw_decode]
  exact Nat.size_le.mpr (b.bound t)
theorem complexWidth {x : S → ℂ} (w : C k G x) (t : S) : height (x t) ≤ k :=
  max_le (realWidth w.1 t) (realWidth w.2 t)

/-- An LDL step takes at most 3k+130 bits on k-bit entries. -/
theorem peakBound {A : S → LDL.Mat n} (a : Matrix n k G A)
    (hk : 1 ≤ k) (t : S) : peak (A t)+65 ≤ 3^n*(k+65) := by
  induction n generalizing k G with
  | zero => simp [peak]
  | succ n ih =>
    obtain ⟨D,p,l⟩ := vector sc (x := fun t => LDL.column 64 (A t)) (columnNet hk a)
    have b : Matrix (n+1) k D A := sv _ (sv _ sc) p.sub a
    obtain ⟨_,_,z⟩ := vector (sv _ sc) (x := fun t => LDL.trailing 64 (A t))
      (fun i => Calc.vec sc (fun j => trailNet b l i j))
    have step : entryWidth k+65 = 3*(k+65) := by
      unfold entryWidth updateWidth scaledWidth divWidth
      omega
    have e := ih z (by omega)
    rw [step,← Nat.mul_assoc,← pow_succ] at e
    have m : (Finset.univ.sup fun i => Finset.univ.sup fun j => height (A t i j)) ≤ k :=
      Finset.sup_le fun i _ => Finset.sup_le fun j _ => complexWidth (a i j) t
    have y := Nat.le_mul_of_pos_left (k+65) (by positivity : 0 < 3^(n+1))
    rw [peak]
    omega

theorem publicPeak (h : FinitePE.Fits p) (L : Static P k) (T : Trap p) (j : Fin p.n) :
    peak (assembled P T j) ≤ 3^p.mBar*(matWidth p k+65) := by
  have w : TrapW p (∅ : Ctx Unit) (fun _ => T) := fun i l a => zc _
  obtain ⟨_,_,b⟩ := vector (sv _ sc) (x := fun _ : Unit => block ⟨0,T,0⟩ P j)
    (fun i => Calc.vec sc (fun a => blockNet L h w j i a))
  obtain ⟨_,_,a⟩ := vector (sv _ sc) (x := fun _ : Unit => assembled P T j)
    (fun i => Calc.vec sc (fun a => assembledNet L j b i a))
  exact (Nat.le_add_right _ 65).trans (peakBound a (by unfold matWidth; omega) ())

def WideEnough (p : Params) (k : ℕ) :=
  ∀ j : Place p, p.betaG^j.val < 2^k ∧ GPV.normSq p j.val < 2^k

def gpvWidth (p : Params) := Finset.univ.sup fun j : Place p =>
  max (p.betaG^j.val).size (GPV.normSq p j.val).size
def constantsWidth (P : Profile p) := [base P,alpha P,cross P,bottomRoot P].toFinset.sup
  fun x => (raw x).natAbs.size
def rootsWidth (P : Profile p) := Finset.univ.sup fun j => Finset.univ.sup fun i =>
  height (P.roots j i)
def shiftWidth (P : Profile p) :=
  CDT.shift (Noise.params ⟨p.sigma,fun _ => 0,some p.keyCutoff⟩) +
  CDT.shift ⟨0,⌊(P.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊,fun _ => 0⟩ +
  Finset.univ.sup fun e => CDT.shift ⟨0,BlockSampler.gadgetSigma P e,fun _ => 0⟩

def profileBits (P : Profile p) :=
  65+SetupNet.small p+(2*P.seedCut+1).size+constantsWidth P+rootsWidth P+shiftWidth P+gpvWidth p

def publicWidth (P : Profile p) :=
  profileBits P + 3^p.mBar*(matWidth p (profileBits P)+65)

theorem staticEnough (z : BlockSampler.Initialized P f) (w : Roots P) (l : profileBits P ≤ k) :
    Static P k := by
  unfold profileBits at l
  have s : shiftWidth P ≤ k := by omega
  unfold shiftWidth at s
  refine ⟨z.precision,z.grid,w,by omega,by omega,(Nat.size_le.mp (by omega)).le,?_,?_,
    by omega,by omega,?_⟩
  · intro a ha
    exact Finset.sup_le_iff.mp (by omega : constantsWidth P ≤ k) a (List.mem_toFinset.mpr ha)
  · intro i j
    have e := Finset.sup_le_iff.mp (by omega : rootsWidth P ≤ k) i (Finset.mem_univ _)
    exact Finset.sup_le_iff.mp e j (Finset.mem_univ _)
  · intro e
    exact (Finset.le_sup (f := fun i => CDT.shift
      ⟨0,BlockSampler.gadgetSigma P i,fun _ => 0⟩) (Finset.mem_univ e)).trans (by omega)

theorem publicWidths (h : FinitePE.Fits p) (z : BlockSampler.Initialized P f) (w : Roots P) :
    Limits P (publicWidth P) ∧ WideEnough p (publicWidth P) := by
  have l : profileBits P ≤ publicWidth P := Nat.le_add_right _ _
  refine ⟨⟨staticEnough z w l,fun T j =>
    (publicPeak h (staticEnough z w le_rfl) T j).trans (Nat.le_add_left _ _)⟩,?_⟩
  intro j
  have b : gpvWidth p ≤ publicWidth P := (Nat.le_add_left _ _).trans l
  have a := Finset.sup_le_iff.mp b j (Finset.mem_univ _)
  exact ⟨Nat.size_le.mp (max_le_iff.mp a).1,Nat.size_le.mp (max_le_iff.mp a).2⟩

theorem allWidths (h : FinitePE.Fits p) (z : BlockSampler.Initialized P f)
    (w : Roots P) : ∃ k, Limits P k ∧ WideEnough p k :=
  ⟨publicWidth P,publicWidths h z w⟩

end
end ExpLUTSaved.KeyNet
