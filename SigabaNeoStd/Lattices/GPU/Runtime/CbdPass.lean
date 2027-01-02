import SigabaNeoStd.Lattices.GPU.Runtime.CbdArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

/-! The two passes consume exactly eta bits each. A second pass may
begin in the middle of a word, including the final physical word. -/
def enough (v : Input) (c : Cursor) :=
  c.Valid v.words ∧ v.eta ≤ c.remaining v.words

theorem start (v : Input) : enough v .empty := by
  refine ⟨Cursor.start _,?_⟩
  simp only [Cursor.remaining,Cursor.left,Cursor.empty,Input.words];omega

theorem Valid.rounds (h : Valid v) : 0 < v.rounds := by
  unfold Input.rounds;have := h.eta;omega

theorem Valid.active (h : Valid v) (hj : j < v.rounds) :
    64*j < v.eta ∧ 0 < v.width j ∧ v.width j ≤ 64 ∧ 64*(j+1) < B := by
  unfold Input.rounds at hj
  unfold Input.width
  have := h.limitEta
  omega

theorem total_le (v : Input) (i : ℕ) (c : Cursor) (j : ℕ) :
    (v.pass i c j).total ≤ 64*j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have b := popBound ((v.pass i c j).cursor.take (v.xs i) (v.width j))
    simp only [Input.pass]
    omega

theorem validPass (h : Valid v) (i : ℕ) (b : enough v c) (hj : j ≤ v.rounds) :
    (v.pass i c j).cursor.Valid v.words ∧
    (v.pass i c j).cursor.remaining v.words = c.remaining v.words-min (64*j) v.eta := by
  induction j with
  | zero => simpa [Input.pass] using b.1
  | succ j ih =>
    obtain ⟨ok,eq⟩ := ih (by omega)
    have a := h.active hj
    have e := b.2
    have lim : v.width j ≤ (v.pass i c j).cursor.remaining v.words := by
      unfold Input.width;omega
    obtain ⟨next,r⟩ := Cursor.next ok (coin_lt v.x v.words i) a.2.2.1 lim
    refine ⟨next,?_⟩
    simp only [Input.pass]
    change ((v.pass i c j).cursor.after (coin v.x v.words i) (v.width j)).remaining v.words = _
    rw [r,eq];unfold Input.width;omega

theorem second (h : Valid v) (i : ℕ) : enough v (v.positive i).cursor := by
  obtain ⟨a,b⟩ := validPass h i (start v) (le_refl _)
  refine ⟨a,?_⟩
  rw [Input.positive,b]
  simp only [Cursor.remaining,Cursor.left,Cursor.empty,Input.words];omega

theorem diff (h : Valid v) (i : ℕ) :
    minus (v.positive i).total (v.negative i).total = v.word i := by
  have b : (v.negative i).total < B := by
    refine (total_le v i (v.positive i).cursor v.rounds).trans_lt ?_
    unfold Input.rounds
    have := h.limitEta;omega
  exact minus_eq _ _ (by unfold base;omega)

def rawWidth (v : Input) (j : ℕ) := min64 (minus v.eta (64*j)) 64
def chunk (v : Input) (j : ℕ) := cvt (rawWidth v j)

theorem rawWidth_eq (h : Valid v) (hj : j < v.rounds) : rawWidth v j = v.width j := by
  have b := (h.active hj).1
  have := h.limitEta
  rw [rawWidth,diff_eq (by omega) b.le,min64_eq (by omega) (by decide)]
  rfl

theorem chunk_eq (h : Valid v) (hj : j < v.rounds) : chunk v j = v.width j := by
  have := (h.active hj).2.2.1
  rw [chunk,rawWidth_eq h hj,cvt_eq (by omega)]

theorem nonempty (h : Valid v) (hj : j < v.rounds) :
    IntOp.taken (Sample.eq32 (chunk v j) 0) = false := by
  have a := h.active hj
  rw [chunk_eq h hj,eq32_eq (by omega) (by decide),IntOp.taken_bit,
    decide_eq_false (by omega)]

theorem advancing (h : Valid v) (hj : j < v.rounds) :
    plus (64*j) 64 = 64*(j+1) ∧
    IntOp.taken (AluOp.apply (.setp .gt 64 false) [v.eta,plus (64*j) 64]) =
      decide (j+1 < v.rounds) := by
  have := (h.active hj).2.2.2
  have := h.limitEta
  have eq : plus (64*j) 64 = 64*(j+1) := by rw [plus_eq];unfold base;omega
  refine ⟨eq,?_⟩
  rw [eq,IntOp.gtU_eq (by omega) (by omega),IntOp.taken_bit,Bool.eq_iff_iff,
    decide_eq_true_eq,decide_eq_true_eq,Input.rounds]
  omega

theorem update (h : Valid v) (i : ℕ) (c : Cursor) (hj : j < v.rounds) :
    plus (AluOp.apply (.cvt 64 32 false)
      [AluOp.apply (.popc 64) [(v.pass i c j).cursor.take (v.xs i) (v.width j)]])
      (v.pass i c j).total = (v.pass i c (j+1)).total := by
  rw [pop_eq,plus_eq]
  exact Nat.mod_eq_of_lt ((total_le _ _ _ _).trans_lt (h.active hj).2.2.2)

end SigabaNeo.Lattices.GPU.Runtime.Cbd
