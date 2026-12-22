import PE.ExpLUT.Practical.Reliability.CalendarFixtureCounter

/-! Relate machine-word test address arithmetic to the checked permutation, including the final extension interval. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

/-- Word arithmetic for the test-only permutation from row-major
storage to attempt-major counters. The key prefix never moves. -/
def stop (r : UInt64) := 8797921738752+256*r*7801405440
def rowId (r n : UInt64) := if r=23 then n/23 else n/64
def rep (r n : UInt64) := n-rowId r n*r

def beginAt (t : UInt64) : UInt64 :=
  if t=0 then 8797921738752 else 45986768486400+(t-1)*256*7801405440

def center (r d : UInt64) :=
  let n := d/7801405440
  beginAt (rep r n)+rowId r n*7801405440+d%7801405440

def shift (r a : UInt64) :=
  if a < 8797921738752 then a
  else if stop r ≤ a then 10795081531392+(a-stop r)
  else center r (a-8797921738752)

theorem uplus (x y : UInt64) (h : x.toNat+y.toNat < 2^64) :
    (x+y).toNat = x.toNat+y.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

theorem utimes (x y : UInt64) (h : x.toNat*y.toNat < 2^64) :
    (x*y).toNat = x.toNat*y.toNat := by rw [UInt64.toNat_mul,Nat.mod_eq_of_lt h]

variable {r : ℕ}
theorem stop_eq (hr : r = 23 ∨ r = 64) :
    (stop (UInt64.ofNat r)).toNat = columnEnd r := by
  rcases hr with rfl|rfl <;> rfl

theorem row_eq (hr : r = 23 ∨ r = 64) (n : UInt64) :
    (rowId (UInt64.ofNat r) n).toNat = n.toNat/r := by
  rcases hr with rfl|rfl
  · rw [rowId,ite_eq_left (by rfl),UInt64.toNat_div];rfl
  · rw [rowId,ite_eq_right (by decide),UInt64.toNat_div];rfl

theorem rep_eq (hr : r = 23 ∨ r = 64) (n : UInt64) :
    (rep (UInt64.ofNat r) n).toNat = n.toNat-n.toNat/r*r := by
  have hv : (UInt64.ofNat r).toNat = r := UInt64.toNat_ofNat_of_lt' (by change r < 2^64; omega)
  have hu := Nat.div_mul_le_self n.toNat r
  rw [rep,UInt64.toNat_sub_of_le,utimes,row_eq hr,hv]
  · rw [row_eq hr,hv]
    exact hu.trans_lt n.toNat_lt
  · rw [UInt64.le_iff_toNat_le,utimes,row_eq hr,hv]
    · exact hu
    · rw [row_eq hr,hv]
      exact hu.trans_lt n.toNat_lt

theorem begin_eq (t : UInt64) (ht : t.toNat < 64) :
    (beginAt t).toNat = if t.toNat = 0 then E else 5*E+C+(t.toNat-1)*C := by
  by_cases he : t=0
  · subst t;rfl
  have hn : t.toNat ≠ 0 := fun hx => he (UInt64.toNat_inj.mp hx)
  have h₁ : 1 ≤ t := by rw [UInt64.le_iff_toNat_le];change 1 ≤ _; omega
  have h₂ := UInt64.toNat_sub_of_le t 1 h₁
  change (t-1).toNat = t.toNat-1 at h₂
  have h₃ : ((t-1)*256).toNat = (t.toNat-1)*256 := by
    rw [utimes,h₂]
    · rfl
    · rw [h₂];change _*256 < _;omega
  have h₄ : ((t-1)*256*7801405440).toNat = (t.toNat-1)*256*7801405440 := by
    rw [utimes,h₃]
    · rfl
    · rw [h₃];change _*7801405440 < _;omega
  rw [beginAt,ite_eq_right he,ite_eq_right hn,uplus,h₄]
  · rw [Nat.mul_assoc];rfl
  · rw [h₄];change 45986768486400+_ < _;omega

theorem center_eq (hr : r = 23 ∨ r = 64) (d : UInt64) (hd : d.toNat < 256*r*B) :
    (center (UInt64.ofNat r) d).toNat =
      let block := d.toNat/B
      let row := block/r
      let t := block-row*r
      (if t = 0 then E else 5*E+C+(t-1)*C) + row*B + d.toNat%B := by
  let n := d/7801405440
  let u := UInt64.ofNat r
  have hn : n.toNat = d.toNat/B := UInt64.toNat_div _ _
  have hg : n.toNat < 256*r := by
    rw [hn,Nat.div_lt_iff_lt_mul (by decide : 0<B)]
    exact hd
  have hh : n.toNat/r < 256 := (Nat.div_lt_iff_lt_mul (by omega : 0<r)).mpr hg
  have ht : (rep u n).toNat < 64 := by
    rw [rep_eq hr]
    rcases hr with rfl|rfl <;> omega
  have hs := begin_eq _ ht
  have hl : (beginAt (rep u n)).toNat < 2^48 := by
    rw [hs]
    unfold E C B
    split <;> omega
  have hb : (rowId u n*7801405440).toNat = n.toNat/r*B := by
    rw [utimes,row_eq hr]
    · rfl
    · rw [row_eq hr]
      change _*7801405440 < _
      omega
  have hstep := uplus (beginAt (rep u n)) (rowId u n*7801405440)
    (by rw [hb];unfold B;omega)
  have hj : (d%7801405440).toNat = d.toNat%B := UInt64.toNat_mod _ _
  change (beginAt (rep u n)+rowId u n*7801405440+d%7801405440).toNat = _
  rw [uplus,hstep,hb,hj,hs,rep_eq hr,hn]
  rw [hstep,hb,hj]
  unfold B
  omega

theorem shift_eq (hr : r = 23 ∨ r = 64) (a : UInt64) (ha : a.toNat < keyWords r) :
    (shift (UInt64.ofNat r) a).toNat = permute r a.toNat := by
  have hb : columnEnd r < 2^48 := lt_of_lt_of_le
    (by unfold keyWords E;omega) (regression_limits r hr).1
  have hw : a < 8797921738752 ↔ a.toNat < E := UInt64.lt_iff_toNat_lt
  have hv : stop (UInt64.ofNat r) ≤ a ↔ columnEnd r ≤ a.toNat := by
    rw [UInt64.le_iff_toNat_le,stop_eq hr]
  rw [shift,permute]
  by_cases hx : a.toNat < E
  · rw [ite_eq_left hx,ite_eq_left (hw.mpr hx)]
  rw [ite_eq_right hx,ite_eq_right (mt hw.mp hx)]
  by_cases hy : columnEnd r ≤ a.toNat
  · have hs := hv.mpr hy
    rw [ite_eq_left hs,ite_eq_left hy,uplus,UInt64.toNat_sub_of_le _ _ hs,stop_eq hr]
    · rfl
    · rw [UInt64.toNat_sub_of_le _ _ hs,stop_eq hr]
      change 10795081531392+_ < _
      unfold keyWords E at ha
      omega
  rw [ite_eq_right hy,ite_eq_right (mt hv.mp hy)]
  have hd : (a-8797921738752).toNat = a.toNat-E :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (le_of_not_gt hx))
  rw [center_eq hr,hd]
  rw [hd];unfold columnEnd at hy;omega

theorem permute_lt (hr : 0 < r) {x : ℕ} (h : x < keyWords r) :
    permute r x < keyWords r := by
  obtain ⟨a,ha⟩ := (index r).surjective ⟨x,h⟩
  have he : address a = x := congrArg Fin.val ha
  rw [← he,permute_address]
  exact sorted_bound hr a

theorem shifted_bound (hr : r = 23 ∨ r = 64) (s : Domain) (a : UInt64)
    (ha : a.toNat < limit r s) :
    (if s = Domain.key then permute r a.toNat else a.toNat) < 2^48 := by
  by_cases he : s = Domain.key
  · subst s
    rw [ite_eq_left rfl]
    exact (permute_lt (by omega : 0 < r) ha).trans_le (regression_limits r hr).1
  rw [ite_eq_right he]
  cases s with
  | setup => rw [limit,sizes.1] at ha;omega
  | key => contradiction
  | enc => rw [limit,sizes.2.1] at ha;omega

#print axioms shift_eq
#print axioms shifted_bound

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
