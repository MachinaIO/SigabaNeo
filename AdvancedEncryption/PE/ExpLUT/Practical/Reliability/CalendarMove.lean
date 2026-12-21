import PE.ExpLUT.Practical.Reliability.CalendarSegments

/-! Word-level compaction, including the skipped self-copy, preservation of the sibling triple and separation from other active lanes. -/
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
set_option maxRecDepth 2300

/-- Copy one contiguous span of whole words. For a leftward copy the
destination lies before the source or is the very same interval. -/
def copySpan (dst : Heap) (j n : ℕ) (src : Heap) (k : ℕ) : Heap :=
  fun i => if j ≤ i ∧ i < j+n then src (k+(i-j)) else dst i

theorem placed {i n : ℕ} (dst src : Heap) (j k : ℕ) (hi : i < n) :
    copySpan dst j n src k (j+i) = src (k+i) := by
  rw [copySpan,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem unchanged {j n i : ℕ} (dst src : Heap) (k : ℕ) (h : i < j ∨ j+n ≤ i) :
    copySpan dst j n src k i = dst i := by
  rw [copySpan,ite_eq_right (by omega)]

namespace Region
variable (a : Region)
def words := a.draws*a.width
def offset (w : Fin a.draws) (j : Fin a.width) := w.val*a.width+j.val
def pos (lane : ℕ) (w : Fin a.draws) (j : Fin a.width) :=
  lane*a.words + a.offset w j

theorem within (w : Fin a.draws) (j : Fin a.width) : a.offset w j < a.words :=
  rank_lt w.isLt j.isLt

theorem slot {lane : ℕ} (w : Fin a.draws) (j : Fin a.width) :
    lane*a.words ≤ a.pos lane w j ∧ a.pos lane w j < (lane+1)*a.words := by
  have h := a.within w j
  rw [Nat.succ_mul,pos];omega

theorem part (lane : ℕ) (w : Fin a.draws) (j : Fin a.width) :
    a.pos lane w j = lane*a.words+w.val*a.width+j.val := (Nat.add_assoc _ _ _).symm

theorem regions {i k : ℕ} (hi : i < k) :
    i*a.words+a.words ≤ k*a.words := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

/-- The implementation skips the copy when i=k. -/
def move (h : Heap) (i k : ℕ) :=
  if k = i then h else copySpan h (k*a.words) a.words h (i*a.words)

def replace (h : Heap) (i k : ℕ) (w : Fin a.draws) (data : Heap) :=
  copySpan (a.move h i k) (k*a.words+w.val*a.width) a.width data 0

theorem moved (h : Heap) (i k : ℕ) (w : Fin a.draws) (j : Fin a.width) :
    a.move h i k (a.pos k w j) = h (a.pos i w j) := by
  rw [move]
  split
  · subst k;rfl
  · exact placed h h _ _ (a.within w j)

theorem refreshed (h : Heap) (i k : ℕ) (w : Fin a.draws) (data : Heap) (j : Fin a.width) :
    a.replace h i k w data (a.pos k w j) = data j.val := by
  rw [replace,part,placed _ _ _ _ j.isLt,Nat.zero_add]

theorem sibling (h : Heap) (i k : ℕ) (w : Fin a.draws) (data : Heap)
    (u : Fin a.draws) (hu : u ≠ w) (j : Fin a.width) :
    a.replace h i k w data (a.pos k u j) = h (a.pos i u j) := by
  rw [replace,unchanged,moved]
  rw [part]
  rcases lt_or_gt_of_ne hu with h|h
  · have he := rank_lt (show u.val < w.val from h) j.isLt
    omega
  · have he := Nat.mul_le_mul_right a.width (show w.val+1 ≤ u.val from h)
    rw [Nat.succ_mul] at he
    omega

theorem other_lane (h : Heap) (i k : ℕ) (w : Fin a.draws) (data : Heap)
    (l : ℕ) (hl : l ≠ k) (u : Fin a.draws) (j : Fin a.width) :
    a.replace h i k w data (a.pos l u j) = h (a.pos l u j) := by
  have hs := a.slot (lane:=l) u j
  have he := Nat.mul_le_mul_right a.width (show w.val+1 ≤ a.draws from w.isLt)
  rw [Nat.succ_mul] at he
  change _ ≤ a.words at he
  have sep : a.pos l u j < k*a.words ∨ k*a.words+a.words ≤ a.pos l u j := by
    rcases lt_or_gt_of_ne hl with h|h
    · exact Or.inl (hs.2.trans_le (Nat.mul_le_mul_right _ (show l+1 ≤ k from h)))
    · exact Or.inr ((a.regions h).trans hs.1)
  rw [replace,unchanged _ _ _ (by omega),move]
  split
  · rfl
  · exact unchanged _ _ _ sep

#print axioms sibling
#print axioms other_lane
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
