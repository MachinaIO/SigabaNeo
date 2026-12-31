import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateSubtract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Widths
import SigabaNeoStd.Lattices.Trapdoor.MP12.Digits

/-!
# The remainder update and the last digit test in gadget_kernel

After a digit `j` is accepted at position `i + 1`, `gadget_column` in `cuda/mp12.cuh`
subtracts `j * 2^(i+1)` from the two-word remainder, halves the power, lowers the position
and passes the next norm on. Instructions 4974 to 4994 of gadget_kernel carry this out, and
instruction 4995 returns to the head of the digit loop at instruction 2510 while the position
is not zero. The accepted digit stays in register 2315.

At position zero, instructions 4996 to 5015 test that the remainder lies within 1024 of
zero and join the result with the lane flag in register 4461, which instruction 4968 of the
digit store sets. The leader falls through instruction 5016 to the store at instruction
5017. Every other lane jumps to instruction 5019. Both hold a clear register 27 there.

The blocks write registers 27, 40, 2248, 2252, 2256, 2257, 2258 and 4465 to 4492.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (Words word Holds Yields lo hi widen narrow)
open Distance (Trace)
open Distance.Trace (block push fits)
open SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Lattices.GPU.Trapdoor.Geometric (normAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {γ : SymRegs}

variable {x y j : ℤ} {i nrm f m r : ℕ}

/-! ## Registers -/

/-- The registers that instructions 4974 to 5015 write. -/
def written (r : ℕ) : Bool :=
  r == 27 || r == 40 || r == 2248 || r == 2252 || r == 2256 || r == 2257 || r == 2258 ||
    (decide (4465 ≤ r) && decide (r ≤ 4492))

/-- The registers that the blocks write or read. -/
def touched (r : ℕ) : Bool := written r || r == 2315 || r == 2260 || r == 4461

/-- The registers at instruction 4974: the remainder `x`, the accepted digit `j`, the power
and the position of that digit, the next norm and the lane flag. -/
def before (x j : ℤ) (i nrm f : ℕ) : Words :=
  [(2248,lo x),(2252,hi x),(2315,lo j),(2257,2^(i+1)),(2258,i+1),(2260,nrm),(4461,f)]

/-- The registers after the update: the remainder `y`, the halved power, the lowered
position, the norm, the digit and the lane flag. -/
def next (y j : ℤ) (i nrm f : ℕ) : Words :=
  [(2248,lo y),(2252,hi y),(2257,2^i),(2258,i),(2256,nrm),(2315,lo j),(2260,nrm),
   (4461,f)]

/-- The registers after the last digit test: a clear register 27 above the updated ones. -/
def last (y j : ℤ) (nrm f : ℕ) : Words := (27,0)::next y j 0 nrm f

theorem lo_lt (x : ℤ) : lo x < 2^64 := by
  unfold lo ofInt
  omega

theorem hi_lt (x : ℤ) : hi x < 2^64 := by
  unfold hi ofInt
  omega

theorem before_small (hi : i < 63) (hn : nrm < 2^64) (hf : f < 2^64) :
    fits (before x j i nrm f) :=
  And.intro (lo_lt x) (And.intro (hi_lt x) (And.intro (lo_lt j)
    (And.intro (Nat.pow_lt_pow_right (by decide) (by omega)) (And.intro (by omega)
      (And.intro hn (And.intro hf trivial))))))

theorem next_small (hi : i < 63) (hn : nrm < 2^64) (hf : f < 2^64) :
    fits (next y j i nrm f) :=
  And.intro (lo_lt y) (And.intro (hi_lt y)
    (And.intro (Nat.pow_lt_pow_right (by decide) (by omega)) (And.intro (by omega)
      (And.intro hn (And.intro (lo_lt j) (And.intro hn (And.intro hf trivial)))))))

/-- A register that the blocks do not touch is not written and is not a register of the entry. -/
theorem fresh (h : touched r = false) :
    written r = false ∧ word (before x j i nrm f) r = none := by
  constructor
  · unfold touched at h
    simp only [Bool.or_eq_false_iff] at h
    exact h.1.1.1
  · cases k : word (before x j i nrm f) r with
    | none => rfl
    | some v =>
      have hc := Distance.word_mem k
      simp only [before,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
      rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
        cases (h : true = false)

/-- `norm_at` fits one word at every digit position. -/
theorem normAt_lt (hi : i ≤ 30) : normAt 2 i < 2^64 := by
  have h : 2^i < (2013265921:ℕ) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hi) (by decide)
  exact (Geometric.normAt_lt (by decide) h).trans (by decide)

/-! ## The instructions -/

/-- The loop branch and the exit branch. -/
theorem branches :
    gadget_kernel.body[4995]? = some (some (4476,true),.bra 2510) ∧
    gadget_kernel.body[5016]? = some (some (4492,true),.bra 5019) := ⟨rfl,rfl⟩

private theorem halve (hi : i < 63) : (AluOp.shr 64 false).apply [2^(i+1),1] = 2^i := by
  have c : Nat.min (1 % 2^32) 64 = 1 := by decide
  have lt : 2^(i+1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [AluOp.apply,Bool.false_eq_true,ite_false,c,Nat.mod_eq_of_lt lt,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_succ,Nat.pow_one,Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem lower (hi : i < 2^32) : (AluOp.add 32).apply [i+1,4294967295] = i := by
  change (i+1+4294967295) % 2^32 = i
  omega

private theorem test (hi : i < 2^31) :
    (AluOp.setp .ne 32 true).apply [i,0] = if i = 0 then 0 else 1 := by
  have a : Lachesis.toInt 32 i = i := by
    unfold Lachesis.toInt
    split <;> omega
  have b : Lachesis.toInt 32 0 = 0 := by decide
  simp only [AluOp.apply,Cmp.on,Cmp.test,ite_true,a,b]
  by_cases c : i = 0 <;> simp [c]

private theorem inside (hm : m ≤ 2048) : (AluOp.setp .gt 64 false).apply [m,2048] = 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]
  split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

/-- Instructions 4974 to 4994. -/
theorem update (hj : -2^63 ≤ j ∧ j < 2^63) (hi : i < 30) :
    Yields (block 4974 21) (before x j i nrm f)
      ((4476,if i = 0 then 0 else 1)::next (Digits.remaining 2 i x j) j i nrm f) := by
  have hD : 2^(i+1) < 2^63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : x - j * ((2^(i+1) : ℕ) : ℤ) = Digits.remaining 2 i x j := by
    unfold Digits.remaining
    push_cast
    ring
  have s := sub_scaled x hj hD
  rw [e] at s
  have c : (AluOp.setp .ne 32 true).apply [(AluOp.add 32).apply [i+1,4294967295],0] =
      if i = 0 then 0 else 1 := by
    rw [lower (by omega),test (by omega)]
  exact ⟨_,rfl,congrArg some c,congrArg some s.1,congrArg some s.2,
    congrArg some (halve (by omega)),congrArg some (lower (by omega)),rfl,rfl,rfl,rfl,
    trivial⟩

/-- Instructions 4996 to 5006: the remainder plus 1024. -/
theorem shift (h : y + 1024 = m) (hm : m ≤ 2048) :
    Yields (block 4996 11) (next y j 0 nrm f) ((4477,m)::(4481,0)::next y j 0 nrm f) := by
  have a := add_word y (a := 1024) (by decide)
  have w := words_small (X := y + ((1024 : ℕ) : ℤ)) h (by omega)
  rw [w.1,w.2] at a
  exact ⟨_,rfl,congrArg some a.1,congrArg some a.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩

/-- Instructions 5007 to 5010: the sum is a single word that does not exceed 2048. -/
theorem compare (hm : m ≤ 2048) :
    Yields (block 5007 4) ((4477,m)::(4481,0)::next y j 0 nrm f)
      ((4485,1)::(4487,0)::(4488,0)::next y j 0 nrm f) :=
  ⟨_,rfl,rfl,rfl,congrArg some (inside hm),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Instructions 5011 to 5015: register 27 is clear and register 4492 is the lane flag. -/
theorem flag (hf : f = 0 ∨ f = 1) :
    Yields (block 5011 5) ((4485,1)::(4487,0)::(4488,0)::next y j 0 nrm f)
      ((4492,f)::last y j nrm f) := by
  rcases hf with rfl|rfl <;>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-! ## The lanes -/

/-- Instructions 4974 to 4995 at a position above zero: the lane returns to the head of the
digit loop with the updated remainder, the halved power, the lowered position, the norm in
register 2256 and the digit still in register 2315. Untouched registers are kept. -/
theorem loop (hc : (P.env t).code = gadget_kernel.body) (pos : 0 < i) (hi : i < 30)
    (hj : -2^63 ≤ j ∧ j < 2^63) (hn : nrm < 2^64) (hf : f < 2^64)
    (hγ : ∀ e ∈ γ, touched e.1 = false)
    (hs : Abs s 4974 (push (before x j i nrm f) γ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 2510 (push (next (Digits.remaining 2 i x j) j i nrm f) γ) := by
  have tr : Trace P t R M N written s 4974 (before x j i nrm f) :=
    Trace.enter written hs (before_small (by omega) hn hf) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have tr := tr.more hc 21 rfl (update hj hi)
  rw [ite_eq_right (by omega)] at tr
  have tr := tr.jump hc branches.1 rfl
  have tr := tr.keep (σ := next (Digits.remaining 2 i x j) j i nrm f)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact tr.replace (next_small (by omega) hn hf) (fun e he => fresh (hγ e he)) hs

/-- Instructions 4974 to 5015 at position zero with a final remainder within 1024 of zero:
the lane reaches the exit branch with the lane flag in register 4492. -/
theorem exit (hc : (P.env t).code = gadget_kernel.body)
    (hj : -2^63 ≤ j ∧ j < 2^63) (hn : nrm < 2^64) (hf : f = 0 ∨ f = 1)
    (hy : |Digits.remaining 2 0 x j| ≤ 1024)
    (hs : Abs s 4974 (push (before x j 0 nrm f) γ)) :
    Trace P t R M N written s 5016 ((4492,f)::last (Digits.remaining 2 0 x j) j nrm f) := by
  obtain ⟨below,above⟩ := abs_le.mp hy
  obtain ⟨m,hm⟩ : ∃ m : ℕ, Digits.remaining 2 0 x j + 1024 = m :=
    ⟨(Digits.remaining 2 0 x j + 1024).toNat,by omega⟩
  have tr : Trace P t R M N written s 4974 (before x j 0 nrm f) :=
    Trace.enter written hs (before_small (by decide) hn (by omega)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have tr := tr.more hc 21 rfl (update hj (by decide))
  have tr := tr.fall hc branches.1 rfl
  have tr := tr.keep (σ := next (Digits.remaining 2 0 x j) j 0 nrm f)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have tr := tr.more hc 11 rfl (shift hm (by omega))
  have tr := tr.more hc 4 rfl (compare (by omega))
  exact tr.more hc 5 rfl (flag hf)

/-- The leader at position zero falls through the exit branch to the store at instruction
5017 with a clear register 27. Untouched registers are kept. -/
theorem leader (hc : (P.env t).code = gadget_kernel.body)
    (hj : -2^63 ≤ j ∧ j < 2^63) (hn : nrm < 2^64)
    (hy : |Digits.remaining 2 0 x j| ≤ 1024) (hγ : ∀ e ∈ γ, touched e.1 = false)
    (hs : Abs s 4974 (push (before x j 0 nrm 0) γ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5017 (push (last (Digits.remaining 2 0 x j) j nrm 0) γ) := by
  have tr := (exit (R := R) (M := M) (N := N) hc hj hn (Or.inl rfl) hy hs).fall hc
    branches.2 rfl
  have tr := tr.keep (σ := last (Digits.remaining 2 0 x j) j nrm 0)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact tr.replace (And.intro (by decide) (next_small (by decide) hn (by decide)))
    (fun e he => fresh (hγ e he)) hs

/-- Every other lane at position zero jumps to instruction 5019 with a clear register 27.
Untouched registers are kept. -/
theorem follower (hc : (P.env t).code = gadget_kernel.body)
    (hj : -2^63 ≤ j ∧ j < 2^63) (hn : nrm < 2^64)
    (hy : |Digits.remaining 2 0 x j| ≤ 1024) (hγ : ∀ e ∈ γ, touched e.1 = false)
    (hs : Abs s 4974 (push (before x j 0 nrm 1) γ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5019 (push (last (Digits.remaining 2 0 x j) j nrm 1) γ) := by
  have tr := (exit (R := R) (M := M) (N := N) hc hj hn (Or.inr rfl) hy hs).jump hc
    branches.2 rfl
  have tr := tr.keep (σ := last (Digits.remaining 2 0 x j) j nrm 1)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact tr.replace (And.intro (by decide) (next_small (by decide) hn (by decide)))
    (fun e he => fresh (hγ e he)) hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
