import PE.ExpLUT.Practical.Reliability.CalendarPhase

/-! Concrete decryption calls on a single online accumulator, parameterized by its physical EvalCT band. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3600

variable (K : PK calendar) (q : Query) (v : Key calendar) (a : Disk)

def phaseAnchor (z : Memory) (i : Wave) :=
  let b := mac true false 0 295 clear (anchorBlock K q) (encoded (a i))
  op false true i z b

def phaseHelper (r : Rank) (z : Memory) (i : Wave) :=
  let key := keyTile v (posH i r)
  let corr := correction true key clear
  op false true 0 (mac false true i 60 z (cipherHelper K q r) key) corr

def phaseDC (z : Memory) (i : Wave) :=
  mac false true i 30 z (cipherDC K q) (keyTile v (posD i))

def phaseLast (out : Memory) (b : ℕ) (z : Memory) :=
  let key := keyTile v posO
  let d := mac false true 0 60 z (band out (2+b)) key
  mac false false 0 60 d (band out 1) key

def Stored (a : Disk) := ∀ i j, |a i j| ≤ 2610114297

variable {z : Memory} {x : PolyQ}
theorem phaseAnchor_eq (ha : Stored a) (h : One z x) (i : Wave) :
    One (phaseAnchor K q a z i) (x - termA K q a i) := by
  have hk := encoded_eq (x := a i) (fun j => (ha i j).trans_lt (by decide))
  exact subtract_rotated i h (product (by decide) (online_anchors K q) hk)

theorem phaseHelper_eq (hv : restricted v) (r : Rank) (h : One z x) (i : Wave) :
    One (phaseHelper K q v r z i) (x - termH K q v r i) := by
  rw [termH,← sub_sub]
  have hk := keyTile_eq hv (posH i r)
  exact minus_eq (minus_dot i (by decide) h (online_helper K q r) hk) (correction_right hk)

theorem phaseDC_eq (hv : restricted v) (h : One z x) (i : Wave) :
    One (phaseDC K q v z i) (x - termD K q v i) :=
  minus_dot i (by decide) h (online_dc K q) (keyTile_eq hv (posD i))

theorem phaseLast_eq {n : ℕ} (qs : Fin n → Query) (i : Fin n) (hv : restricted v) (h : One z x) :
    One (phaseLast v (evaluated K qs) i z) (x - termO K (qs i) v) := by
  rw [termO,show ∀ a b c : PolyQ, a-(b-c) = a-b+c from fun a b c => by abel]
  have hk := keyTile_eq hv posO
  exact plus_dot 0 (by decide) (minus_dot 0 (by decide) h (query_band K qs i) hk)
    (public_band K qs 1 (by decide)) hk

#print axioms phaseAnchor_eq
#print axioms phaseHelper_eq
#print axioms phaseLast_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
