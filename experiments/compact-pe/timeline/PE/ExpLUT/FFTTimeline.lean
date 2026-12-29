import PE.ExpLUT.FFTRounds

/-!
# One butterfly per public tick

A tier of exponent d has d/2+1 butterfly rounds. Its successor has
exponent d-d/2+1. Thus the cost in ticks telescopes across the recursion
tree, even when d is odd. In the reverse traversal the list of tiers is
reversed while the local butterfly order stays increasing.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree

variable {D : Dims} {κ r R v d i k j t : ℕ} {p : Plan} {e : Env}

def count (d : ℕ) := d/2+1
def limit (r : ℕ) := r + 2 * Nat.clog 2 r

structure Slot where
  degree : ℕ
  row : ℕ

def advance (a : Slot) : Slot :=
  if a.row+1 = count a.degree then ⟨CoeffFFT.nextExp a.degree,0⟩
  else ⟨a.degree,a.row+1⟩

def flip (a : Slot) : Slot := ⟨a.degree,count a.degree - (a.row+1)⟩

def entry (r : ℕ) : ℕ → Slot
  | 0 => ⟨r,0⟩
  | i+1 => advance (entry r i)

def live (r : ℕ) (a : Slot) := 3 ≤ a.degree ∧ a.degree ≤ r ∧ a.row < count a.degree

theorem valid (hr : 3 ≤ r) (t : ℕ) : live r (entry r t) := by
  induction t with
  | zero => exact ⟨hr,le_rfl,Nat.succ_pos _⟩
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨lo,hi⟩ := Sweep.next_bounds _ h1
    rw [entry,advance]
    split
    · exact ⟨lo,hi.trans h2,Nat.succ_pos _⟩
    · exact ⟨h1,h2,by dsimp; omega⟩

theorem live.flip_ok {a : Slot} (h : live r a) : live r (flip a) :=
  ⟨h.1,h.2.1,by have := h.2.2; simp only [flip]; omega⟩

def length (r i : ℕ) := r + 2*i - (tier r 5 i).e

theorem zero_length (r : ℕ) : length r 0 = 0 := by simp [length,tier]

theorem stride (hr : 3 ≤ r) (i : ℕ) :
    length r (i+1) = length r i + count (tier r 5 i).e := by
  have h := (Sweep.fixed hr 5 i).2
  rw [length,length,tier_step]
  change r+2*(i+1) - CoeffFFT.nextExp (tier r 5 i).e = _
  unfold count CoeffFFT.nextExp
  omega

theorem exact_length (hr : 3 ≤ r) :
    length r (depth r) = r-3 + 2*depth r := by
  rw [length,Sweep.end_exp hr 5 le_rfl]
  omega

theorem finish_le (hr : 3 ≤ r) : length r (depth r) ≤ limit r := by
  rw [exact_length hr, limit]
  have : depth r ≤ Nat.clog 2 r := (Floating.limits hr).2.1
  omega

theorem room (h : Sweep.Bounds D p e r R v) : limit r ≤ 2^R := by
  have hs := h.depth
  have hr := (Floating.limits h.first).2.2
  have bound := Nat.lt_two_pow_self (n := R-2)
  have eq : 2^R = 2^(R-2)*4 := by
    conv => lhs; rw [show R = R-2+2 by omega,pow_add]
    rfl
  rw [eq,limit]
  unfold Floating.rounds at hr
  omega

theorem ticks_eval (h : Sweep.Bounds D p e r R v) : ticks.eval κ e = limit r := by
  simp [ticks,Size.eval,h.level,limit]

theorem consecutive {b : ℕ} (a : entry r t = ⟨b,0⟩) (hj : j < count b) :
    entry r (t+j) = ⟨b,j⟩ := by
  induction j with
  | zero => exact a
  | succ j ih =>
    rw [← Nat.add_assoc,entry,ih (by omega),advance,ite_eq_right (by dsimp; omega)]

theorem at_start (hr : 3 ≤ r) (i : ℕ) :
    entry r (length r i) = ⟨(tier r 5 i).e,0⟩ := by
  induction i with
  | zero => rw [zero_length]; rfl
  | succ i ih =>
    rw [stride hr, count,← Nat.add_assoc,entry,consecutive ih (Nat.lt_succ_self _),
      advance,tier_step]
    simp only [count,ite_true] <;> rfl

theorem at_round (hr : 3 ≤ r) (hj : j < count (tier r 5 i).e) :
    entry r (length r i + j) = ⟨(tier r 5 i).e,j⟩ :=
  consecutive (at_start hr i) hj

theorem at_rest (hr : 3 ≤ r) (ht : length r (depth r) ≤ t) : (entry r t).degree = 3 := by
  induction t, ht using Nat.le_induction with
  | base => rw [at_start hr]; exact Sweep.end_exp hr 5 le_rfl
  | succ k _ ih =>
    rw [entry,advance]
    split <;> simp only [ih]; rfl

def code (r : ℕ) (inv : Bool) (t : ℕ) : Slot :=
  if inv then flip (entry r (limit r-1-t)) else entry r t

theorem code_ok (hr : 3 ≤ r) (inv : Bool) (t : ℕ) : live r (code r inv t) := by
  unfold code
  split
  · exact (valid hr _).flip_ok
  · exact valid hr _

theorem ascending (hr : 3 ≤ r) (hi : i ≤ depth r) : length r i ≤ length r (depth r) := by
  have h0 : Monotone (length r) := monotone_nat_of_le_succ (fun j => by
    rw [stride hr]; exact Nat.le_add_right _ _)
  exact h0 hi

theorem reversed (hr : 3 ≤ r) (hi : i < depth r) (hj : j < count (tier r 5 i).e) :
    code r true (limit r - length r (i+1) + j) = ⟨(tier r 5 i).e,j⟩ := by
  have hr' : length r (i+1) ≤ limit r := (ascending hr hi).trans (finish_le hr)
  have hs := stride hr i
  have hrj : count (tier r 5 i).e - (j+1) < count (tier r 5 i).e := by omega
  have h := at_round hr hrj
  rw [code,ite_eq_left rfl,show limit r-1-(limit r - length r (i+1)+j) =
      length r i + (count (tier r 5 i).e - (j+1)) by omega,h,flip]
  simp only [Slot.mk.injEq,true_and]
  omega

theorem reverse_rest (hr : 3 ≤ r) (ht : t < limit r - length r (depth r)) :
    (code r true t).degree = 3 := by
  apply at_rest hr (t := limit r-1-t)
  omega

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
