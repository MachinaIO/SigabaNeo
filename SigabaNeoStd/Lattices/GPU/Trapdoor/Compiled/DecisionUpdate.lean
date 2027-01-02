import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionValue
import SigabaNeoStd.GPU.PTX.Block.Conditions
import SigabaNeoStd.GPU.PTX.Block.Sends

/-! # Thread zero adds the signed plane sum and preserves the loop registers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Straight

set_option maxRecDepth 32768
set_option maxHeartbeats 7500000


def signed128 (y : ℤ) := (y+2^127)%2^128-2^127

theorem sign_range (y : ℤ) : Term.Signed (signed128 y) := by unfold Term.Signed signed128;omega

theorem sign_lo (y : ℤ) : lo (signed128 y) = lo y := by unfold lo signed128;omega

theorem sign_hi (y : ℤ) : hi (signed128 y) = hi y := by unfold hi signed128;omega

def Mode.shift (m : Mode) (s j : ℕ) := m.atSite (208-s+j*s) (24*j)

def Mode.update (m : Mode) (s j x : ℕ) (y : ℤ) :=
  (Accumulator.addTerm x (signed128 y) (m.shift s j)).toNat

theorem Mode.update_eq (m : Mode) (s j x : ℕ) (y : ℤ) :
    m.update s j x y = (((x:ℤ) + signed128 y * 2^(m.shift s j)) % 2^352).toNat := by
  rw [Mode.update,Accumulator.addTerm_eq _ (sign_range y).small]

def Mode.firstAdd (m : Mode) (s j x : ℕ) (y : ℤ) : Bindings :=
  m.atSite ((218,lo y)::(219,hi y)::(71,j)::(293,s)::digits 70 x)
    ((190,lo y)::(191,hi y)::(45,j)::digits 24 x)

def Mode.marks (m : Mode) (a n j i : ℕ) : Bindings :=
  (m.atSite 292 264,bit (decide (i ≠ 0)))::(m.atSite 71 45,j)::m.permanent a n i

def Mode.adding (m : Mode) (a n s j x : ℕ) (y : ℤ) :=
  point (m.atSite 289 271) (m.firstAdd s j x y ++ m.marks a n j 0)

def Mode.increment (m : Mode) (a n j x i : ℕ) :=
  point (m.atSite 598 578)
    (digits (m.atSite 70 24) (if i = 0 then x else 0) ++ m.marks a n j i)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {m : Mode} {a n s j i x : ℕ} {y : ℤ}

private theorem known (z : Thread) (rs : Bindings) : Known z 0 rs ↔ Scalar.holds z rs := by
  induction rs with
  | nil => exact Iff.rfl
  | cons p _ ih => rw [Known,Scalar.holds,Nat.zero_add,ih]

private theorem saved {z w : Thread} {permit : Reg → Bool} {rs : Bindings}
    (keep : ∀ r, permit r = false → w.regs r = z.regs r)
    (check : rs.all (fun p => !permit p.1) = true) (h : Scalar.holds z rs) :
    Scalar.holds w rs := by
  induction rs with
  | nil => trivial
  | cons p _ ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at check
    exact ⟨(keep _ check.1).trans h.1,ih check.2 h.2⟩

theorem addPlane (hc : (P.env t).code = m.code)
    (hs : s ≤ 37) (hj : j < m.atSite 3 11) (a n x : ℕ) (y : ℤ) :
    Moves P t R blank M N (m.adding a n s j x y)
      (m.increment a n j (m.update s j x y) 0) := by
  intro z h
  let permit := m.atSite Term.firstWrites Term.refillWrites
  let r := m.atSite 70 24
  have fwd : Forward m.code (m.atSite 289 271) (m.atSite 598 578) permit
      (m.firstAdd s j x y) (Term.words r x (signed128 y) (m.shift s j)) := by
    have e : m.firstAdd s j x y = m.firstAdd s j x (signed128 y) := by
      simp only [Mode.firstAdd,sign_lo,sign_hi]
    rw [e]
    cases m
    · exact Term.allFirst x (signed128 y) s j hs hj
    · exact Term.allRefill x (signed128 y) j hj
  have start : Known z 0 (m.firstAdd s j x y) := by
    rw [known]
    apply h.holds
    cases m
    · exact kept% 15
    · exact kept% 14
  have intact : Scalar.holds z (m.marks a n j 0) := by
    apply h.holds
    cases m
    · exact kept% 13
    · exact kept% 18
  obtain ⟨w,p,ok,line,hw,frame⟩ := fwd.run (R:=R) (M:=M) (N:=N) hc h.safe h.pc start
  have eq : Term.words r x (signed128 y) (m.shift s j) = digits r (m.update s j x y) := by
    apply List.map_congr_left
    intro k hk
    rw [Term.word_eq (sign_range y) x _ (List.mem_range.mp hk)]
    rfl
  rw [known,eq] at hw
  have keep : (m.marks a n j 0).all (fun p => !permit p.1) = true := by cases m <;> rfl
  exact ⟨w,p,(Scalar.Live.refl ok).cut line (hw.append (saved frame keep intact))⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
