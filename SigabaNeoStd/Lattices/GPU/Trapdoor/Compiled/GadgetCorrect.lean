import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateSubtract

/-!
# Integer correction of the common quotient hint

Every stage applies the same subtraction and two conditional corrections.
At PC 276 the two guard operands are both zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (lo hi low Yields)
open Distance (Trace)
open Distance.Trace (block)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {base : ℕ} {D r w a d : ℕ} {v B f : ℤ}

/-- Floating point division and the two integer corrections. -/
def fixing (r : ℕ) : Bool := r == 145 || (decide (180 ≤ r) && decide (r ≤ 235))

def hinted (v f : ℤ) (D : ℕ) : LiftFix.Words :=
  [(188,lo f),(174,D),(162,lo v),(163,hi v)]

def divided (v : ℤ) (D : ℕ) : LiftFix.Words :=
  [(235,0),(223,lo (v / D)),(225,(v % D).toNat),(229,0)]

private theorem subtract (hf : -2^63 ≤ f ∧ f < 2^63) (hd : D < 2^63) :
    Yields (block 218 17) (hinted v f D)
      [(194,lo (v - f*D)),(198,hi (v - f*D)),(188,lo f),(174,D)] := by
  have h := Update.sub_scaled v hf hd
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem lower (hd : D < 2^63) (hB : -(D:ℤ) ≤ B ∧ B < 2*D) :
    Yields (block 235 3) [(194,lo B),(198,hi B),(188,lo f),(174,D)]
      [(203,lo (f - low B)),(204,low B * D),(194,lo B),(198,hi B),(174,D)] := by
  have m := LiftFix.mask (f := f) hd hB
  exact ⟨_,rfl,congrArg some m.1,congrArg some m.2,rfl,rfl,rfl,trivial⟩

private theorem restore (ha : a < 2^64) :
    Yields (block 238 11) [(203,w),(204,a),(194,lo B),(198,hi B),(174,D)]
      [(205,lo (B + a)),(209,hi (B + a)),(203,w),(174,D)] := by
  have h := LiftFix.add_words B ha
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem above (hr : r < 2^64) (hd : D < 2^63) :
    (AluOp.setp .ge 64 false).apply [r,D] = if D ≤ r then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]
  split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> split <;> omega

private theorem compare (hr : r < 2^64) (hd : D < 2^63) :
    Yields (block 249 4) [(205,r),(209,0),(203,w),(174,D)]
      [(213,1),(215,4294967295),(216,if D ≤ r then 1 else 0),(205,r),(209,0),(203,w),(174,D)] :=
  ⟨_,rfl,rfl,rfl,congrArg some (above hr hd),rfl,rfl,rfl,rfl,trivial⟩

private theorem raise (hd : d = 0 ∨ d = 1) :
    Yields (block 253 8)
      [(213,1),(215,4294967295),(216,d),(205,r),(209,0),(203,w),(174,D)]
      [(223,(w+d) % 2^64),(224,d*D),(205,r),(209,0),(174,D)] := by
  rcases hd with rfl|rfl <;> simp only [zero_mul,one_mul] <;>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem reduce (hr : r < 2^64) (ha : a < 2^64) :
    Yields (block 261 12) [(223,w),(224,a),(205,r),(209,0),(174,D)]
      [(225,lo ((r:ℤ) - a)),(229,hi ((r:ℤ) - a)),(223,w),(174,D)] := by
  have e := Update.words_small (X := (r:ℤ)) rfl hr
  have h := LiftFix.sub_words e.1.symm e.2.symm ha
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem range (hr : r < D) (hd : D < 2^63) :
    Yields (block 273 3) [(225,r),(229,0),(223,w),(174,D)]
      [(235,0),(223,w),(225,r),(229,0)] := by
  have e := (above (r := r) (by omega) hd).trans (ite_eq_right (not_le.mpr hr))
  have h : (AluOp.or 1).apply [0,(AluOp.setp .ge 64 false).apply [r,D]] = 0 := by
    rw [e]
    rfl
  exact ⟨_,rfl,congrArg some h,rfl,rfl,rfl,trivial⟩

theorem correct (hc : (P.env t).code = (kernel base w).body)
    (hD : 0 < D) (hd : D < 2^63) (h : |f - v / D| ≤ 1) (hf : -2^63 ≤ f ∧ f < 2^63)
    (r : Trace P t R M N fixing s 218 (hinted v f D)) :
    Trace P t R M N fixing s 276 (divided v D) := by
  obtain ⟨hb,m,d,hm,bm,bn,ed,bd,bdD,q,a⟩ := LiftFix.correction hD hd h
  have e₁ := Update.words_small hm bm
  have hr := Int.emod_lt_of_pos v (by omega : (0:ℤ) < D)
  have hp := Int.emod_nonneg v (by omega : (D:ℤ) ≠ 0)
  have e₂ := Update.words_small (Int.toNat_of_nonneg hp).symm (by omega)
  have r := r.more hc 17 rfl (subtract hf hd)
  have r := r.more hc 3 rfl (lower hd hb)
  have r := r.more hc 11 rfl (restore bn)
  rw [e₁.1,e₁.2] at r
  have r := r.more hc 4 rfl (compare bm hd)
  rw [← ed] at r
  have r := r.more hc 8 rfl (raise bd)
  have r := r.more hc 12 rfl (reduce bm bdD)
  rw [q,a,e₂.1,e₂.2] at r
  have r := r.more hc 3 rfl (range (by omega) hd)
  exact r

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
