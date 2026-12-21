import PE.ExpLUT.Practical.FastWords.Width

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open BlockSampler BlockSampler.IntegerTable
variable {w : Inputs} {a b : ℤ} {x : Q}
variable {v : Compact.R p} {i : Tower p} {j : Place p} {r : Fin p.n} {D : Draws p}

def canonical (v : Compact.R p) (i : Tower p) (r : Fin p.n) : ℤ :=
  (((v r).val : ZMod (p.qPrimes.get i)).val : ℤ)

def rest (v : Compact.R p) (D : Draws p) (i : Tower p) (r : Fin p.n) : ℤ :=
  liftValue v D i r - ∑ b : Place p, (p.betaG:ℤ)^b.val * D.a i b r

def Start (D : Draws p) (i : Tower p) (r : Fin p.n) :=
  ∀ b, D.a i b r = 0

def liftWord (v : Compact.R p) (i : Tower p) (r : Fin p.n) :=
  (Q.int (canonical v i r)).flip.over (Q.int ↑(p.qPrimes.get i))

def startWord (v : Compact.R p) (i : Tower p) (r : Fin p.n) (t : ℤ) :=
  (Q.int (canonical v i r)).plus ((Q.int t).times (Q.int ↑(p.qPrimes.get i)))

def digitWord (x : Q) (j : Place p) :=
  (x.times (digitPower p j.val)).over (digitNorm p j.val)

def updateWord (x : Q) (j : Place p) (a : ℤ) :=
  x.minus ((Q.int a).times (digitPower p j.val))

def lastWord (x : Q) : ℤ := if x.neg then -↑x.mag.hi.val else ↑x.mag.hi.val

theorem whole_int (ha : |a| < 2^64) : Whole (Q.int a) a :=
  int_good (by rw [← Int.natCast_natAbs] at ha; unfold R FixedPoint.Limbs.radix;omega)

theorem NatRep.whole (h : NatRep x (n*R)) : Whole x n := by
  rwa [NatRep,Nat.cast_mul,show (↑R:ℤ) = rawOne by decide] at h

theorem Whole.last (h : Whole x a) (ha : |a| ≤ 2^20) :
    ¬x.bad ∧ x.mag.hi.val < 2^63 ∧ lastWord x = a := by
  have hh := Good.high h
  rw [Int.natAbs_mul,show rawOne.natAbs = R by decide,Nat.mul_div_cancel _ (by decide)] at hh
  have he := Good.val h
  rw [Q.val,FixedPoint.Limbs.signed,Good.mag h,Int.natAbs_mul] at he
  rw [← Int.natCast_natAbs] at ha
  refine ⟨Good.clean h,by omega,?_⟩
  rw [lastWord,hh]
  simp only [rawOne] at he
  split at he <;> rename_i hx <;> simp only [hx,ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem canonical_range (g : Geometry P) (v : Compact.R p) (i : Tower p) (r : Fin p.n) :
    0 ≤ canonical v i r ∧ canonical v i r < ↑(p.qPrimes.get i) := by
  let : NeZero (p.qPrimes.get i) := ⟨(g.primes i).1.ne'⟩
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

theorem rest_lift (h : Start D i r) (hj : j.val = 0) (t : ℤ) :
    rest v (GPV.write (i,r,j) D t) i r = canonical v i r + t * ↑(p.qPrimes.get i) := by
  unfold Start at h
  simp [rest,GPV.write,hj,h,liftValue,canonical,mul_comm]

theorem rest_digit (hj : j.val ≠ 0) (h : D.a i j r = 0) (a : ℤ) :
    rest v (GPV.write (i,r,j) D a) i r =
      rest v D i r - a * (p.betaG:ℤ)^j.val := by
  have he (b : Place p) :
      (GPV.write (i,r,j) D a).a i b r = D.a i b r + if j = b then a else 0 := by
    by_cases hb : j = b
    · subst b; simp [GPV.write,hj,h]
    · simp [GPV.write,hj,hb,Ne.symm hb]
  simp only [rest,he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [show liftValue v (GPV.write (i,r,j) D a) i r = liftValue v D i r by
    simp [liftValue,GPV.write,hj]]
  ring

theorem finish_zero (hj : j.val = 0) (h : D.a i j r = 0) :
    finishDigit v D i j r = rest v D i r := by simp [finishDigit,h,hj,rest]

theorem ratio_table (g : Geometry P) (l : Loaded w P) (e : GPV.Event p)
    (he : GPV.center v 64 e D = (a*rawOne).tdiv b)
    (hx : Good x ((a*rawOne).tdiv b)) (ha : |a| < 2^60) :
    SafeTable x (widthWord w e) (digitParams P factors v e D) := by
  have hu : ((a*rawOne).tdiv b).natAbs < 2^124 := by
    rw [Int.natAbs_tdiv,Int.natAbs_mul]
    apply (Nat.div_le_self _ _).trans_lt
    rw [← Int.natCast_natAbs] at ha
    norm_num [rawOne]
    omega
  rw [← he] at hx hu
  exact ⟨hx,width_word g l e,(g.widths e).1,(g.widths e).2.trans (by decide),hu,
    g.initialized.gadget _ _ _⟩

def Call (P : Profile p) (w : Inputs) (v : Compact.R p) (e : GPV.Event p) (D : Draws p) (x : Q) :=
  SafeTable x (widthWord w e) (digitParams P factors v e D)

def Drew (g : Geometry P) (v : Compact.R p) (e : GPV.Event p) (D : Draws p) (z : ℤ) :=
  some z ∈ (draw ((generated P factors g.initialized).gadget v e D)).support

theorem lift_call (g : Geometry P) (l : Loaded w P) (hj : j.val = 0) :
    Call P w v (i,r,j) D (liftWord v i r) := by
  have hp := g.primes i
  have hv := canonical_range g v i r
  have he : Whole (Q.int (canonical v i r)).flip (-canonical v i r) := by
    rw [Whole,neg_mul]
    exact Good.flip (whole_int (by rw [abs_lt];omega))
  exact ratio_table g l _ (by simp [GPV.center,hj,canonical,rawOne])
    (he.over (whole_int (a := ↑(p.qPrimes.get i)) (by rw [abs_lt];omega))
      (by omega) (by rw [abs_lt];omega)) (by rw [abs_lt];omega)

theorem digit_call (g : Geometry P) (l : Loaded w P) (hj : j.val ≠ 0)
    (hx : Whole x (rest v D i r)) (ha : |rest v D i r * (p.betaG:ℤ)^j.val| < 2^60) :
    Call P w v (i,r,j) D (digitWord x j) := by
  have hp := (digit_power g j.isLt).whole
  rw [Nat.cast_pow] at hp
  have hn := (g.norm _ j.isLt).1
  exact ratio_table g l _ (by simp [GPV.center,hj,rest,rawOne])
    ((hx.times hp (by omega)).over (digit_norm g j.isLt).whole (by omega) ha) ha

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
