import PE.ExpLUT.Practical.Reliability.CalendarValues

/-! Prove both rectangle shapes in the indexed sampler. Initial gathers skip the reserved trials. Refills use the original lane and draw. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2700

/-- A reservation has 128 trials per draw, independently of the number
of draws per lane and the number of failures at other lanes. -/
structure Region where
  base : ℕ
  width : ℕ
  draws : ℕ
  jobs : ℕ

namespace Region
variable {a : Region} {n : ℕ}

def stride (a : Region) := 128*a.width
def Fits (a : Region) (n : ℕ) :=
  0 < a.width ∧ 0 < a.draws ∧ a.base+a.jobs*a.draws*a.stride ≤ n

def first (a : Region) (start active : ℕ) : Read :=
  ⟨a.base+start*a.draws*a.stride,a.stride,a.width,active*a.draws⟩

def address (a : Region) (idx which trial : ℕ) :=
  a.base+(idx*a.draws+which)*a.stride+trial*a.width

def again (a : Region) (idx which trial : ℕ) : Read :=
  ⟨a.address idx which trial,a.stride,a.width,1⟩

theorem rank_lt {m i d j : ℕ} (hi : i < m) (hj : j < d) :
    i*d+j < m*d := by
  have hm := Nat.mul_le_mul_right d (show i+1 ≤ m from hi)
  rw [Nat.succ_mul] at hm
  omega

theorem first_safe (h : a.Fits n) {start active : ℕ} (hl : 0 < active)
    (hh : start+active ≤ a.jobs) : (a.first start active).guard n := by
  have h₁ : a.width ≤ a.stride := by unfold stride; omega
  have h₂ := Nat.mul_pos hl h.2.1
  have h₃ := Nat.mul_le_mul_right a.stride (Nat.mul_le_mul_right a.draws hh)
  rw [Nat.add_mul,Nat.add_mul] at h₃
  have h₄ : (active*a.draws-1)*a.stride+a.stride = active*a.draws*a.stride := by
    rw [← Nat.succ_mul,show (active*a.draws-1).succ = active*a.draws by omega]
  apply Read.guard_iff.mpr
  refine ⟨h.1,h₂,h₁,?_⟩
  have hn := h.2.2
  dsimp only [first]
  omega

theorem last_bound (h : a.Fits n) {i j t : ℕ} (hi : i < a.jobs)
    (hj : j < a.draws) (ht : t < 128) :
    a.address i j t + a.width ≤ n := by
  have hr := Nat.mul_le_mul_right a.stride (rank_lt hi hj)
  rw [Nat.succ_mul] at hr
  have he : t*a.width+a.width ≤ a.stride := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right a.width ht
  have hn := h.2.2
  unfold address
  omega

theorem again_safe (h : a.Fits n) {i j t : ℕ} (hi : i < a.jobs)
    (hj : j < a.draws) (ht : t < 128) :
    (a.again i j t).guard n := by
  apply Read.guard_iff.mpr
  refine ⟨h.1,Nat.zero_lt_one,show a.width ≤ a.stride by unfold stride; omega,?_⟩
  simpa only [again,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using last_bound h hi hj ht

def atStart (a : Region) {start active : ℕ} (idx : Fin active)
    (which : Fin a.draws) (j : Fin a.width) : (a.first start active).Index :=
  (⟨idx.val*a.draws+which.val,rank_lt idx.isLt which.isLt⟩,j)

def atRetry (a : Region) {i w t : ℕ} (j : Fin a.width) : (a.again i w t).Index :=
  (⟨0,Nat.zero_lt_one⟩,j)

theorem locations {start active : ℕ} (i : Fin active) (w : Fin a.draws) (j : Fin a.width) :
    ordinal (a.first start active) (a.atStart (start := start) i w j) =
      i.val*(a.draws*a.width)+w.val*a.width+j.val ∧
    (a.first start active).word (a.atStart (start := start) i w j) = a.address (start+i.val) w 0+j.val := by
  simp only [ordinal,first,atStart,Read.word,address]
  constructor <;> ring

theorem refill {i w t : ℕ} (j : Fin a.width) :
    ordinal (a.again i w t) (a.atRetry (i:=i) (w:=w) (t:=t) j) = j.val ∧
    (a.again i w t).word (a.atRetry (i:=i) (w:=w) (t:=t) j) = a.address i w t+j.val := by
  simp only [ordinal,again,atRetry,Read.word,Nat.zero_mul,Nat.add_zero,Nat.zero_add,and_self]

#print axioms first_safe
#print axioms again_safe
#print axioms locations
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
