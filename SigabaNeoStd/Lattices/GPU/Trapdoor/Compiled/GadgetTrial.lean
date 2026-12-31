import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOffer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarSample
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Shapes

/-!
# Parameters and packed operands shared by the lift and digit proposals

The corrected quotient sets the centre. The distance uses the remainder
and a signed difference from that centre. A missing bucket contributes
zero to the value register and cannot request an exact comparison.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open White.Candidate (bucketOf prefixOf)
open White.Offer (lead)
open Scalar

set_option exponentiation.threshold 512


/-- Register values common to the two inlined samplers. -/
structure Params where
  k : ℕ
  x : ℤ
  D : ℕ
  a : ℕ
  b : ℕ

variable {p : Params} {r : Word64} {u : Words64 3} {s c : ℝ} {h : ℕ}
    {f : Source s c h}

def center (p : Params) := p.x / p.D
def rem (p : Params) := (p.x % p.D).toNat

structure Valid (p : Params) : Prop where
  shift : p.k ≤ 3
  size : |center p| ≤ 2^40
  divisor : 0 < p.D ∧ p.D < 2^63
  first : 0 < p.a ∧ p.a < 2^64
  second : 0 < p.b ∧ p.b < 2^64

structure Matches (p : Params) (f : Source s c h) : Prop extends Valid p where
  half : h = 2^p.k
  ready : Gates.Ready f (.gadget p.D p.a p.b 4) p.x

def value (p : Params) (r : Word64) : ℤ := (Candidate.pointOf p.k (center p) r.val).getD 0

def distance (p : Params) (r : Word64) :=
  Distance.distance (value p r - center p) p.D (rem p)

def arg (p : Params) (r : Word64) := Interval.arg (distance p r) p.a p.b

noncomputable def verdict (p : Params) (r : Word64) :=
  (arg p r).data.test (bucketOf r.val) (lead r.val)

def params (p : Params) (r : Word64) (u : Words64 3) :=
  Sample.pack (ofInt 64 (value p r)) (bucketOf r.val) (distance p r) p.a p.b 16 r u

theorem value_word (p : Params) (r : Word64) :
    Candidate.valueOf p.k 0 (center p) r.val = ofInt 64 (value p r) := by
  unfold Candidate.valueOf value
  cases Candidate.pointOf _ _ _ with
  | some => rfl
  | none => exact White.Candidate.zero_eq.symm

theorem Valid.delta (m : Valid p) (r : Word64) :
    -2^63 ≤ value p r - center p ∧ value p r - center p < 2^63 := by
  have small := abs_le.mp m.size
  unfold value Candidate.pointOf
  cases bucket (White.Candidate.bitsOf r.val) with
  | none => simp only [Option.map_none,Option.getD_none]; omega
  | some b =>
    have w : 2^p.k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) m.shift
    have offset := (Candidate.offsetOf p.k r.val).isLt
    have prod : b.val * 2^p.k ≤ 15*8 := Nat.mul_le_mul (by omega) w
    simp only [Option.map_some,Option.getD_some,candidate]
    split <;> omega

theorem Valid.rem_lt (m : Valid p) : rem p < p.D := by
  have := Int.emod_lt_of_pos p.x (show (0:ℤ) < p.D by exact_mod_cast m.divisor.1)
  have := m.divisor.1
  unfold rem
  omega

theorem Valid.distance_lt (m : Valid p) (r : Word64) : distance p r < 2^128 :=
  (Distance.distance_lt (m.delta r) m.divisor.2 m.rem_lt).trans (by decide)

theorem Valid.sentinel (m : Valid p) (far : bucketOf r.val = 16) :
    verdict p r = some false := by
  unfold verdict arg
  rw [← Interval.test_gadget (m.distance_lt r) m.first m.second
    (White.Candidate.bucketOf_le _),White.Filter.test_eq,ite_eq_left (.inl far)]

theorem Valid.near (m : Valid p) (tie : verdict p r = none) : bucketOf r.val < 16 :=
  lt_of_le_of_ne (White.Candidate.bucketOf_le _) fun e => by
    have := tie.symm.trans (m.sentinel e)
    contradiction

theorem Valid.bounds (m : Valid p) (tie : verdict p r = none) :
    Resolve.Bounds (params p r u) := by
  refine Sample.bounds (m.near tie) (m.distance_lt _) m.first.2 m.second.2 (by decide) ?_
  exact (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' m.first.2 m.second.2.le
    m.second.1) (le_refl _) (by decide)).trans (by decide)

theorem Matches.arg_eq (m : Matches p f) (r : Word64) : f.arg (value p r) = arg p r := by
  rw [m.ready.argument]
  have pos : (0:ℤ) < p.D := by exact_mod_cast m.divisor.1
  have dist : value p r * (p.D:ℤ) - p.x =
      (value p r - center p) * p.D - (rem p:ℤ) := by
    rw [center,rem,Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),sub_mul]
    have e := Int.emod_add_mul_ediv p.x p.D
    rw [mul_comm (p.D:ℤ)] at e
    omega
  change Interval.arg (value p r * p.D - p.x).natAbs p.a p.b = _
  rw [dist]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
