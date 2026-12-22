import PE.ExpLUT.Practical.Reliability.Narrow
import PE.ExpLUT.Practical.CircuitSetup

/-! Setup needs no numerical abort budget for its trapdoor. Bound all public
RNS reads with one reserve event per coefficient and limb, respecting the
actual interleaved helper order and both prime halves of each wide draw. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open ExpLUTSaved

def publicSlots (p : Params) := SetupNet.count p * p.qPrimes.length * p.n

def publicOK (p : Params) (w : Tape) :=
  SlotsGood (available (2^31)) (SetupNet.start p) (publicSlots p) ub w

theorem bind_some {α β : Type} {x : Option α} {g : α → Option β}
    (hx : ∃ a, x = some a) (hg : ∀ a, ∃ b, g a = some b) :
    ∃ b, (x >>= g) = some b := by
  obtain ⟨a,rfl⟩ := hx
  exact hg a

theorem flat {a b i j : ℕ} (hi : i < a) (hj : j < b) : i*b+j < a*b := by
  have h := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at h
  omega

theorem prime_limit (H : Fits p) {l : ℕ} (hl : l ∈ p.qPrimes ++ p.pPrimes) :
    2^64 % l ≤ 2^31 := by
  have z := H.alg.2.1.2.2.2.2.2.2 l hl
  exact (Nat.mod_lt _ z.1.pos).le.trans
    (z.2.1.le.trans (Nat.pow_le_pow_right (by decide) H.limb))

variable (H : Fits p) {w : Tape}

include H in
theorem rns_some (ok : publicOK p w) (q : ℕ) (L : List ℕ)
    (basis : ∀ l ∈ L, l ∈ p.qPrimes ++ p.pPrimes)
    (i : ℕ) (hl : i*p.qPrimes.length + L.length ≤ SetupNet.count p * p.qPrimes.length) :
    ∃ z, rns p.n q L w (SetupNet.start p+i*SetupNet.step p) = some z := by
  unfold rns
  refine bind_some (gather_some _ fun j => gather_some _ fun k => ?_) (fun x => ⟨_,rfl⟩)
  have hj : i*p.qPrimes.length + j.val < SetupNet.count p * p.qPrimes.length :=
    (Nat.add_lt_add_left j.isLt _).trans_le hl
  have h := ok ⟨_,flat hj k.isLt⟩
  have eq : SetupNet.start p + (i*p.qPrimes.length+j.val)*p.n*ub + k.val*ub =
      SetupNet.start p + i*SetupNet.step p + (j.val*p.n+k.val)*ub := by
    unfold SetupNet.step
    ring
  change available (2^31) (slot w
    (SetupNet.start p+((i*p.qPrimes.length+j.val)*p.n+k.val)*ub) ub) at h
  rw [Nat.add_mul, ← Nat.add_assoc, eq] at h
  exact bounded_some (prime_limit H (basis _ (List.get_mem _ _))) h

include H in
theorem single (ok : publicOK p w) (i : ℕ) (hi : i < SetupNet.count p) :
    ∃ z, rns p.n p.q p.qPrimes w (SetupNet.start p+i*SetupNet.step p) = some z :=
  rns_some H ok _ _ (fun _ h => List.mem_append_left _ h) i
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

include H in
theorem double (ok : publicOK p w) (i : ℕ) (hi : i+2 ≤ SetupNet.count p) :
    ∃ z, rns p.n p.Q (p.qPrimes ++ p.pPrimes) w
      (SetupNet.start p+i*SetupNet.step p) = some z := by
  refine rns_some H ok _ _ (fun _ h => h) i ?_
  rw [List.length_append, H.alg.2.1.2.1, ← two_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hi

include H in
/-- Every access in the actual Setup program is covered. Wide polynomials
consume two consecutive prime blocks, including the last companion. -/
theorem setup_some (ht : p.sigmaT = trapdoorStdDev) (ok : publicOK p w) :
    ∃ z, FinitePE.setup p factors w = some z := by
  unfold FinitePE.setup
  refine bind_some (gather_some _ fun i => gather_some _ fun j => ?_) ?_
  · rw [ht]
    exact trap_some _ _ _ _
  intro T
  dsimp only
  refine bind_some (gather_some _ fun i => single H ok i.val (by unfold SetupNet.count; omega)) ?_
  intro L
  refine bind_some (gather_some _ fun r => gather_some _ fun j =>
    bind_some (double H ok _ ?_) (fun _ => ⟨_,rfl⟩)) ?_
  · have := flat r.isLt j.isLt
    unfold SetupNet.count
    omega
  intro A
  refine bind_some (gather_some _ fun j => single H ok _ (by unfold SetupNet.count; omega)) ?_
  intro d
  refine bind_some (gather_some _ fun r => gather_some _ fun j => single H ok _ ?_) ?_
  · have := flat r.isLt j.isLt
    unfold SetupNet.count
    omega
  intro init
  refine bind_some (gather_some _ fun r => gather_some _ fun j => single H ok _ ?_) ?_
  · have := SetupNet.helperIndex p r j
    unfold SetupNet.count
    omega
  intro aux
  refine bind_some (gather_some _ fun j => single H ok _ ?_) ?_
  · have hj : j.val < p.ell*m p := j.isLt
    unfold SetupNet.count
    omega
  intro top
  refine bind_some (gather_some _ fun r => gather_some _ fun j => double H ok _ ?_)
    (fun _ => ⟨_,rfl⟩)
  have := flat r.isLt j.isLt
  unfold SetupNet.count
  omega

def setupLaw (p : Params) := (fair (setupBits p)).map (FinitePE.setup p factors)

include H in
theorem setup_bound (ht : p.sigmaT = trapdoorStdDev) :
    setupLaw p none ≤ (publicSlots p : ℝ≥0∞) * (((2^31 : ℕ) : ℝ≥0∞) / (2^64 : ℕ))^128 := by
  rw [setupLaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (show FinitePE.setup p factors ⁻¹' {none} ⊆
    {w | ¬ publicOK p w} from ?_)).trans
    (slots_bound (available (2^31)) (a := SetupNet.start p) (n := publicSlots p)
      le_rfl (available_mass _ (by decide)).le)
  intro w hw hok
  obtain ⟨z,hz⟩ := setup_some H ht hok
  change FinitePE.setup p factors w = none at hw
  rw [hz] at hw
  cases hw

#print axioms rns_some
#print axioms setup_some
#print axioms setup_bound
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
