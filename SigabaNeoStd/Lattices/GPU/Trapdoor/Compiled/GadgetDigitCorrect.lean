import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateSubtract

/-!
# Correcting the digit quotient and remainder

The two-word subtraction uses the same signed product as the digit
update. The conditional corrections are shared with the lift, with
the current squared norm in place of the fixed modulus.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (Words lo hi low Yields)
open Distance (Trace)
open Distance.Trace (block)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {D r w a d : ℕ} {v B f : ℤ}

/-- Floating point division and the two integer corrections. -/
def fixing (r : ℕ) : Bool := r == 40 || (decide (2334 ≤ r) && decide (r ≤ 2383))

def hinted (v f : ℤ) (D : ℕ) : Words :=
  [(2336,lo f),(2256,D),(2264,lo v),(2263,hi v)]

def divided (v : ℤ) (D : ℕ) : Words :=
  [(2371,lo (v / D)),(2373,(v % D).toNat),(2377,0)]

private theorem subtract (hf : -2^63 ≤ f ∧ f < 2^63) (hd : D < 2^63) :
    Yields (block 2604 17) (hinted v f D)
      [(2342,lo (v - f*D)),(2346,hi (v - f*D)),(2336,lo f),(2256,D)] := by
  have h := Update.sub_scaled v hf hd
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem lower (hd : D < 2^63) (hB : -(D:ℤ) ≤ B ∧ B < 2*D) :
    Yields (block 2621 3) [(2342,lo B),(2346,hi B),(2336,lo f),(2256,D)]
      [(2351,lo (f - low B)),(2352,low B * D),(2342,lo B),(2346,hi B),(2256,D)] := by
  have m := LiftFix.mask (f := f) hd hB
  exact ⟨_,rfl,congrArg some m.1,congrArg some m.2,rfl,rfl,rfl,trivial⟩

private theorem restore (ha : a < 2^64) :
    Yields (block 2624 11) [(2351,w),(2352,a),(2342,lo B),(2346,hi B),(2256,D)]
      [(2353,lo (B + a)),(2357,hi (B + a)),(2351,w),(2256,D)] := by
  have h := LiftFix.add_words B ha
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem above (hr : r < 2^64) (hd : D < 2^63) :
    (AluOp.setp .ge 64 false).apply [r,D] = if D ≤ r then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]
  split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> split <;> omega

private theorem compare (hr : r < 2^64) (hd : D < 2^63) :
    Yields (block 2635 4) [(2353,r),(2357,0),(2351,w),(2256,D)]
      [(2361,1),(2363,4294967295),(2364,if D ≤ r then 1 else 0),(2353,r),(2357,0),(2351,w),(2256,D)] :=
  ⟨_,rfl,rfl,rfl,congrArg some (above hr hd),rfl,rfl,rfl,rfl,trivial⟩

private theorem raise (hd : d = 0 ∨ d = 1) :
    Yields (block 2639 8)
      [(2361,1),(2363,4294967295),(2364,d),(2353,r),(2357,0),(2351,w),(2256,D)]
      [(2371,(w+d) % 2^64),(2372,d*D),(2353,r),(2357,0),(2256,D)] := by
  rcases hd with rfl|rfl <;> simp only [zero_mul,one_mul] <;>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem reduce (hr : r < 2^64) (ha : a < 2^64) :
    Yields (block 2647 12) [(2371,w),(2372,a),(2353,r),(2357,0),(2256,D)]
      [(2373,lo ((r:ℤ) - a)),(2377,hi ((r:ℤ) - a)),(2371,w),(2256,D)] := by
  have e := Update.words_small (X := (r:ℤ)) rfl hr
  have h := LiftFix.sub_words e.1.symm e.2.symm ha
  exact ⟨_,rfl,congrArg some h.1,congrArg some h.2,rfl,rfl,trivial⟩

private theorem range (hr : r < D) (hd : D < 2^63) :
    Yields (block 2659 3) [(2373,r),(2377,0),(2371,w),(2256,D)]
      [(2383,0),(2371,w),(2373,r),(2377,0)] := by
  have e := (above (r := r) (by omega) hd).trans (ite_eq_right (not_le.mpr hr))
  have h : (AluOp.or 1).apply [0,(AluOp.setp .ge 64 false).apply [r,D]] = 0 := by
    rw [e]
    rfl
  exact ⟨_,rfl,congrArg some h,rfl,rfl,rfl,trivial⟩

theorem correct (hc : (P.env t).code = gadget_kernel.body)
    (hD : 0 < D) (hd : D < 2^63) (h : |f - v / D| ≤ 1) (hf : -2^63 ≤ f ∧ f < 2^63)
    (r : Trace P t R M N fixing s 2604 (hinted v f D)) :
    Trace P t R M N fixing s 2663 (divided v D) := by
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
  exact (r.fall hc (dest := 4961) (p := 2383) rfl rfl).keep ⟨rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
