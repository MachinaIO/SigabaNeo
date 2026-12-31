import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitWindow

/-!
# Normalizing a digit numerator on the lane

For a nonzero numerator the shift joins the leading words and the sticky
bit is zero. A zero numerator takes the branch with the result already zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (Words Holds Yields)
open Distance (Trace)
open Distance.Trace (block)
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : Words}

variable {n d x y z o sign : ℕ}

private def aligned (v k sign : ℕ) : Words :=
  [(2303,v / 2^32),(2304,v % 2^32),(2305,0),(2306,0),(2302,k),(2271,sign),(2288,0)]

def ready (n d sign : ℕ) : Words :=
  [(2314,0),(2313,significand n),(2302,count n d),(2271,sign),(2288,0),(2315,0)]

private theorem shifts (h : Window n d x y z o) (hn : 0 < n)
    (small : n < 2^41) (hd : d ≤ 30) :
    Yields (block 2566 6) (selected x y z o sign)
      (aligned (significand n) (count n d) sign) := by
  have a : (AluOp.add 32).apply [o,(AluOp.clz 32).apply [x]] = o + LiftConvert.shift x := by
    rw [LiftConvert.clz_eq h.hi.1 h.hi.2]
    change (o + LiftConvert.shift x) % 2^32 = _
    have := h.offset
    unfold LiftConvert.shift
    omega
  have b := h.shifts hn small hd
  dsimp only at b
  rw [← a] at b
  exact ⟨_,rfl,congrArg some b.1,congrArg some b.2.1,congrArg some b.2.2.1,
    congrArg some b.2.2.2,congrArg some (a.trans (h.count_eq hn small hd)),rfl,rfl,trivial⟩

private theorem pack {v k : ℕ} (hv : v < 2^64) (hk : k < 128) :
    Yields (block 2572 10) (aligned v k sign) [(2314,0),(2313,v),(2302,k),(2271,sign),(2288,0),(2315,0)] := by
  have hi : v / 2^32 < 2^32 := by omega
  have lo : v % 2^32 < 2^32 := by omega
  have f : (AluOp.setp .eq 32 true).apply [k,128] = 0 := by
    rw [alu_setp_eq_32]
    split <;> omega
  have sticky : (AluOp.or 32).apply [v % 2^32,0] = v % 2^32 := by
    change (v % 2^32 ||| 0) % 2^32 = _
    rw [Nat.or_zero,Nat.mod_eq_of_lt lo]
  have value : (AluOp.bfi 64).apply [(AluOp.cvt 64 32 false).apply [v / 2^32],
      (AluOp.cvt 64 32 false).apply [(AluOp.or 32).apply [v % 2^32,0]],32,32] = v := by
    rw [sticky,LiftConvert.widen32 hi,LiftConvert.widen32 lo,LiftConvert.join hi lo]
    omega
  exact ⟨_,rfl,congrArg some f,congrArg some value,rfl,rfl,rfl,rfl,trivial⟩

theorem align (hc : (P.env t).code = gadget_kernel.body)
    (r : Trace P t R M N written s 2566 (selected x y z o sign))
    (h : Window n d x y z o) (hn : 0 < n) (small : n < 2^41) (hd : d ≤ 30) :
    Trace P t R M N written s 2583 (ready n d sign) := by
  have r1 := r.more hc 6 rfl (shifts h hn small hd)
  have r2 := r1.more hc 10 rfl (pack (significand_range hn small).2
    (show count n d < 128 by unfold count; omega))
  exact r2.fall hc (p := 2314) (dest := 2594) rfl rfl

theorem skip (hc : (P.env t).code = gadget_kernel.body)
    (r : Trace P t R M N written s 2566 (selected 0 0 0 96 sign)) :
    Trace P t R M N written s 2594 [(2316,0),(2271,sign),(2288,0),(2315,0)] := by
  have r1 := r.more (σ := [(2314,1),(2316,0),(2271,sign),(2288,0),(2315,0)]) hc 16 rfl
    ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (r1.jump hc (p := 2314) (dest := 2594) rfl rfl).keep ⟨rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
