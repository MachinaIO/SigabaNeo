import PE.ExpLUT.Practical.Source.Size

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]


/-! Executable rational arithmetic for the admission test. All inputs
here precede the covariance assembly and the sampler's LDL calculation. -/

end
abbrev Pair := ℚ × ℚ

def qc (a : Pair) : Pair := (a.1,-a.2)
def qm (a b : Pair) : Pair := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def qtr (a : ℚ) : ℚ :=
  let x := a*2^64
  ((if 0 ≤ x then ⌊x⌋ else -⌊-x⌋ : ℤ) : ℚ)/2^64

def qt (a b : Pair) : Pair :=
  (qtr (a.1*b.1)-qtr (a.2*b.2),qtr (a.1*b.2)+qtr (a.2*b.1))

def qp (w : Pair) : ℕ → Pair
  | 0 => (1,0)
  | i+1 => qt (qp w i) w

def qi : ℕ → Pair
  | 0 => (1,0)
  | i+1 => qm (qi i) (0,1)

def qr (w : Pair) (n j i : ℕ) :=
  let t := ((2*j+1)*i) % (2*n)
  qm (qi (t / (n/2))) (qp w (t % (n/2)))

def smallW : Pair := (18092295058859852117/2^64,3598781241489102187/2^64)
def calendarW : Pair := (18446743988930295426/2^64,1768559435297580/2^64)

abbrev Raw (n a k : ℕ) := Fin a → Fin k → Fin n → ℤ

def qview {n a k : ℕ} (w : Pair) (T : Raw n a k)
    (j : Fin n) (h : Fin k) (l : Fin a) : Pair :=
  ∑ i : Fin n, let z := qr w n j.val i.val
               (qtr (z.1*T l h i),qtr (z.2*T l h i))

noncomputable section
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

def incl : Pair →+ ℂ where
  toFun z := ⟨(z.1:ℝ),(z.2:ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

theorem incl_pair (x y : ℚ) : incl (x,y) = ⟨x,y⟩ := rfl

theorem incl_qc (x : Pair) : incl (qc x) = conj (incl x) := by
  apply Complex.ext <;> simp [incl,qc]

theorem incl_qm (x y : Pair) : incl (qm x y) = incl x * incl y := by
  apply Complex.ext <;> simp [incl,qm]

theorem qtr_correct (x : ℚ) : (qtr x : ℝ) = quantize 64 x := by
  unfold qtr quantize decode trunc
  dsimp only
  rw [show (x:ℝ)*2^64 = ((x*2^64:ℚ):ℝ) by push_cast; rfl]
  simp only [Rat.cast_nonneg, Rat.floor_cast, ← Rat.cast_neg, Rat.floor_cast]
  split_ifs <;> push_cast <;> rfl

theorem incl_qt (x y : Pair) : incl (qt x y) = LDL.times 64 (incl x) (incl y) := by
  apply Complex.ext <;> simp [incl,qt,LDL.times,qtr_correct]

theorem incl_qp (x : Pair) (n : ℕ) : incl (qp x n) = power n (incl x) := by
  induction n with
  | zero => apply Complex.ext <;> simp [qp,incl,power]
  | succ n ih => rw [qp,power,incl_qt,ih]

theorem incl_qi (n : ℕ) : incl (qi n) = Complex.I^n := by
  induction n with
  | zero => apply Complex.ext <;> simp [qi,incl]
  | succ n ih =>
    rw [qi,pow_succ,incl_qm,ih]
    congr 1
    apply Complex.ext <;> simp [incl]

theorem incl_small : incl smallW = primitive 3 := by
  apply Complex.ext <;> simp only [smallW,incl_pair,step3.1.1,step3.2.1] <;> norm_num

theorem incl_calendar : incl calendarW = primitive 14 := by
  apply Complex.ext <;> simp only [calendarW,incl_pair,step14.1.1,step14.2.1] <;> norm_num

def centered (T : Trap p) : Raw p.n p.mBar p.tau :=
  fun a k i => (T a k i).valMinAbs

theorem incl_view {w : Pair} (hw : incl w = primitive d)
    (hr : P.roots = quantizedRoots p d) (hf : bits P = 64) (T : Trap p)
    (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    incl (qview w (centered T) j k a) = viewed P T j k a := by
  rw [qview,map_sum,viewed,embed]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : incl (qr w p.n j.val i.val) = P.roots j i := by
    simp only [qr,incl_qm,incl_qi,incl_qp,hw,hr,quantizedRoots]
  rw [hf,← he]
  apply Complex.ext <;> simp [incl,qtr_correct,LDL.roundC,trapRow,centered]

end
end AdvancedEncryption.ExpLUT.Practical.Source
