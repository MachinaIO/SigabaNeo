import PE.ExpLUT.Practical.IR.WhiteCode

/-! Shared PEIR online computation and exact acceptance condition against immutable slot inputs. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


structure Online where
  rows : Nat
  cols : Nat
  length : Nat
  cache : Output
  samples : Nat → Int

namespace Online
variable (s : Online)

def width := s.rows+s.cols
def white := whites s.cache.data.roots s.width s.length s.samples
def applyAll := seq s.white (runSlots s.cache s.rows s.cols s.length)
def inverseAt (x : Matrix) (i : Nat) :=
  invert s.cache.data.roots s.length x (i/s.length) (i%s.length)

def centers : Program (Option Centers) :=
  seq s.applyAll fun a =>
    if a.ok then collectCenters (s.inverseAt a.matrix) (s.width*s.length) else .ret none

/-- Specification with an immutable input for every frequency.
The color at index j is defined without reading the destination. -/
def colored (a : Nat) :=
  s.cache.color s.rows s.cols s.length (value s.white) (a%s.length) (a/s.length)

def Fits := s.cache.Valid s.rows s.cols s.length (value s.white)

theorem color_lane {j : Nat} (hj : j < s.length) (i : Nat) :
    s.colored (lane s.length j i) =
      s.cache.color s.rows s.cols s.length (value s.white) j i := by
  rw [colored,lane,Nat.mul_comm i s.length,Nat.mul_add_div (by omega : s.length > 0),
    Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem apply_all :
    Reaches s.Fits (fun a => ∀ j < s.length, ∀ i < s.width,
      a (lane s.length j i) = s.colored (lane s.length j i)) (value s.applyAll) := by
  rw [applyAll,value_seq]
  exact (s.cache.run_all s.rows s.cols s.length (value s.white)).weaken Iff.rfl
    (fun _ h j hj i hi => (h j hj i hi).trans (s.color_lane hj i).symm)

theorem inverse_at {a : Nat} (ha : a < s.width*s.length) (ok : (value s.applyAll).ok) :
    s.inverseAt (value s.applyAll).matrix a = s.inverseAt s.colored a := by
  have pos : 0 < s.length := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at ha; omega)
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr ha
  unfold inverseAt invert inverseSum
  rw [← from_eq,← from_eq]
  apply congrArg (fun x => seq x _)
  apply from_congr
  intro j hj
  rw [s.apply_all.result ok j hj _ hi]

def Ready := s.Fits ∧ ∀ a < s.width*s.length, (value (s.inverseAt s.colored a)).bad = false

theorem status : (value s.centers).isSome ↔ s.Ready := by
  rw [centers,value_seq]
  split
  next ok =>
    rw [Ready,← s.apply_all.status,and_iff_right ok,collect_success]
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    rw [s.inverse_at hi ok]
  next bad =>
    rw [Ready,← s.apply_all.status]
    simp [value,bad]

theorem published {cs : Centers} (h : value s.centers = some cs) :
    s.Ready ∧ ∀ a < s.width*s.length, cs a = value (s.inverseAt s.colored a) := by
  have ready := s.status.mp (by rw [h];rfl)
  have ok := s.apply_all.status.mpr ready.1
  rw [centers,value_seq,ite_eq_left ok] at h
  refine ⟨ready,?_⟩
  intro a ha
  rw [collect_at h ha,s.inverse_at ha ok]

end Online

end ExpLUT.LDL
