import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarNumerator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCompare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientResult

/-!
# The scalar comparison up to the cutoff call
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Depot SigabaNeo.Lattices.Trapdoor.MP12 Profile
set_option exponentiation.threshold 1024

/-- The same scalar routine occurs once in the white sampler and twice in
the gadget sampler. The decoded sites differ in operands, code offsets and
the allocation of their local array. -/
structure Site where
  pack : Arguments.Site
  num : Numerator.Site
  cmp : Compare.Site

abbrev Site.f (j : Site) := j.cmp.frame
abbrev Site.c (j : Site) := j.num.arith

structure Layout (j : Site) : Prop where
  pc : j.pack.stop = j.c.pc
  base : j.c.base = j.pack.low+88
  addr : j.pack.frame = j.f.base
  coin : j.cmp.coin.low = j.c.base+4
  first : j.cmp.call.first = Quotient.Exit.stop j.num.gate.shift
  src : ∀ i < 8, j.cmp.call.src i = Quotient.Exit.word j.num.gate.shift i
  limit : j.cmp.coin.low+393 ≤ j.cmp.call.site.base
  cc : j.cmp.call.cc = j.pack.cc
  key : j.cmp.call.bucket = some (j.pack.out 3)

structure Code (j : Site) (k : KDecoded) : Prop where
  layout : Layout j
  valid : j.pack.Valid
  pack : Arguments.Code j.pack k.body
  arith : Arithmetic.Code j.c k.body
  num : Numerator.Code j.num k.body
  divide : Quotient.Result.Code j.num.gate k.body
  call : j.cmp.call.Listing k.body
  cmp : Compare.Code j.cmp k

def distance (x : ℕ → ℕ) := x 3 + 2^64 * x 4
def numerator (x : ℕ → ℕ) := distance x * distance x
def denominator (x : ℕ → ℕ) := Arguments.factor x * Arguments.square x
def tosses (x : ℕ → ℕ) (i : ℕ) := x (8+i)
def ratio (x : ℕ → ℕ) := Fixed.quotient (numerator x) (denominator x)

structure Bounds (x : ℕ → ℕ) : Prop where
  bucket : x 1 ≤ 31
  pre : x 2 < 2^26
  lo : x 3 < 2^64
  hi : x 4 < 2^64
  den : denominator x < 2^249
  coins : ∀ i < 3, tosses x i < 2^64

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc}
  {u : Lanes lanes gx gy gz} {k : KDecoded} {R : Loc → Prop} {M N : Mem} {l : Loc}
  {j : Site} {s a b y z : Thread} {x : ℕ → ℕ}

theorem arithmetic (h : Arguments.Exit j.pack x s a) (ok : j.pack.Valid)
    (ly : Layout j) (hx : Bounds x) :
    Arithmetic.Entry j.c a j.f.base (x 3) (x 4)
      (Arguments.factor x % 2^64) (Arguments.factor x / 2^64)
      (Arguments.square x % 2^64) (Arguments.square x / 2^64) := by
  have eq : ∀ i, j.c.base+i = j.pack.out i := by
    intro i
    rw [ly.base, Nat.add_assoc]
    rfl
  have half : ∀ v : ℕ, v < 2^128 → v / 2^64 < 2^64 := by
    intro v hv
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hv
  constructor
  · rw [← ly.addr, ← Nat.add_zero j.c.base,eq]; exact h.frame
  · rw [Arithmetic.Site.numLow,eq,← Nat.mod_eq_of_lt hx.lo]; exact h.numLow
  · rw [Arithmetic.Site.numHigh,eq,← Nat.mod_eq_of_lt hx.hi]; exact h.numHigh
  · rw [Arithmetic.Site.numTop,eq,← Nat.mod_eq_of_lt hx.hi]; exact h.numTop
  · rw [Arithmetic.Site.leftLow,eq]; exact h.factorLow
  · rw [Arithmetic.Site.leftHigh,eq]; exact h.factorHigh
  · rw [Arithmetic.Site.leftTop,eq]; exact h.factorTop
  · rw [Arithmetic.Site.rightLow,eq]; exact h.squareLow
  · rw [Arithmetic.Site.rightHigh,eq]; exact h.squareHigh
  · rw [Arithmetic.Site.rightTop,eq]; exact h.squareTop
  · rw [← ly.addr]; exact ok.frame
  · exact hx.lo
  · exact hx.hi
  · exact Nat.mod_lt _ (by decide)
  · exact half _ (Arguments.factor_lt _)
  · exact Nat.mod_lt _ (by decide)
  · exact half _ (Arguments.square_lt _)

theorem coin_bytes (h : Arguments.Exit j.pack x s a) (ly : Layout j)
    (out : Arithmetic.Exit j.c a b j.f.base (numerator x) (denominator x)) :
    ∀ n < 3, ∀ i < 8, b.regs (Quotient.Exit.byte j.num.gate.shift (8*n+i)) =
      some (bits (tosses x n) (8*i) 8) := by
  intro n hn i hi
  have e : Quotient.Exit.byte j.num.gate.shift (8*n+i) = j.pack.byte (8+n) i := by
    change j.c.base+93-125+(8*n+i) = j.pack.low+(Arguments.offset (8+n)+i)
    rw [ly.base]
    interval_cases n <;> norm_num [Arguments.offset,List.getD] <;> omega
  rw [out.kept _ (.inl (by change j.c.base+93-125+(8*n+i) < j.c.base+15; rw [ly.base]; omega)),e]
  exact h.bytes (8+n) (by omega) i (by interval_cases n <;> exact hi)


/-- Register values live across the cutoff subroutine. -/
structure Saved (j : Site) (x : ℕ → ℕ) (s z : Thread) : Prop where
  thr : z.regs j.cmp.coin.thr = some (j.f.base+96)
  coin : z.regs j.cmp.coin.coin = some (j.f.base+120)
  pre : z.regs j.cmp.coin.pre = some (x 2)
  a : z.regs j.cmp.coin.a = some (x 8)
  b : z.regs j.cmp.coin.b = some (x 9)
  d : z.regs j.cmp.coin.d = some (x 10)
  kept : ∀ r < j.pack.low, j.pack.cc ≠ some r → z.regs r = s.regs r

theorem saved (h : Arguments.Exit j.pack x s a) (ly : Layout j) (hx : Bounds x)
    (hf : j.f.In k) (out : Arithmetic.Exit j.c a b j.f.base (numerator x) (denominator x))
    (q : Quotient.Result.Out j.num.gate b z (ratio x) (tosses x)) :
    j.cmp.call.Input z (ratio x) (x 1) ∧ Saved j x s z := by
  have addr : ∀ i < 5, z.regs (j.c.ptr i) = some (j.f.base + Arithmetic.Site.frame i) := by
    intro i hi
    have lt : j.f.base + Arithmetic.Site.frame i < 2^64 := by
      have room := hf.room
      interval_cases i <;> norm_num [Arithmetic.Site.frame,List.getD] <;> omega
    rw [q.low (by change j.c.base+93+i < j.c.base+93+7; omega),
      out.ptrs i hi,Nat.mod_eq_of_lt lt]
  have same : ∀ r < j.c.base+15, b.regs r = a.regs r :=
    fun r hr => out.kept r (.inl hr)
  have bucket : b.regs (j.pack.out 3) = some (x 1) := by
    rw [same _ (by rw [ly.base]; unfold Arguments.Site.out; omega),h.bucket,
      Nat.mod_eq_of_lt (show x 1 < 2^32 by have := hx.bucket; omega)]
  refine ⟨q.input ly.first ly.src ly.key ?_ bucket,?_⟩
  · change j.pack.low+(88+3) < j.c.base+93+7
    rw [ly.base]; omega
  constructor
  · rw [Coin.Site.thr,ly.coin,show j.c.base+4+92 = j.c.ptr 3 by rfl]
    exact addr 3 (by decide)
  · rw [Coin.Site.coin,ly.coin,show j.c.base+4+93 = j.c.ptr 4 by rfl]
    exact addr 4 (by decide)
  · rw [Coin.Site.pre,ly.coin,q.low (by change j.c.base+4 < j.c.base+93+7; omega),
      same _ (by omega),ly.base,Nat.add_assoc]
    exact h.pre.trans (congrArg some (Nat.mod_eq_of_lt (hx.pre.trans (by decide))))
  · rw [Coin.Site.a,ly.coin]
    exact q.coins 0 (by decide)
  · rw [Coin.Site.b,ly.coin]
    exact q.coins 1 (by decide)
  · rw [Coin.Site.d,ly.coin]
    exact q.coins 2 (by decide)
  · intro r hr ne
    have base := ly.base
    rw [q.low (by change r < j.c.base+93+7; omega),same _ (by omega)]
    exact h.kept _ ⟨.inl hr,ne⟩

noncomputable def divided (f : Depot.Frame) (u : Lanes lanes gx gy gz)
    (x : ℕ → ℕ) (M : Mem) : Mem :=
  Quotient.Result.after f u (numerator x) (denominator x)
    (Numerator.after f u (numerator x) (denominator x) M)

theorem divided_outside {f : Depot.Frame} (n : ¬Numerator.written f u l) :
    divided f u x M l = M l :=
  (Quotient.Result.after_other (fun h => n (.inl h)) (fun h => n (.inr (.inl h)))).trans
    (Numerator.after_other n)

theorem divide (cd : Code j k) (hx : Bounds x)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = k.body)
    (h : Arguments.Exit j.pack x s a)
    (read : ∀ l, whole j.f u l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M (divided j.f u x M)
        a z (Numerator.written j.f u) ∧
      j.cmp.call.Input z (ratio x) (x 1) ∧ Saved j x s z := by
  have hf : j.f.In k := cd.cmp.frame
  have denom : (Arguments.factor x % 2^64 + 2^64 * (Arguments.factor x / 2^64)) *
      (Arguments.square x % 2^64 + 2^64 * (Arguments.square x / 2^64)) < 2^249 := by
    rw [Arguments.halves,Arguments.halves]
    exact hx.den
  have first := Numerator.run_entry (M := M) (R := R) (args := args) (heap := heap)
    cd.arith cd.num hf hc h.safe (h.line.trans cd.layout.pc)
    (arithmetic h cd.valid cd.layout hx) denom
    (fun l e => read l (e.elim (·.whole (by decide)) (·.whole (by decide))))
  rw [Arguments.halves,Arguments.halves] at first
  obtain ⟨b,y,p,ar,gate⟩ := first
  have ptr : ∀ i < 3, b.regs (j.c.ptr i) = some (j.f.base+Arithmetic.Site.frame i) := by
    intro i hi
    rw [ar.ptrs i (by omega),Nat.mod_eq_of_lt]
    have room := hf.room
    interval_cases i <;> norm_num [Arithmetic.Site.frame,List.getD] <;> omega
  obtain ⟨z,lane,out⟩ := Quotient.Result.run (R := R) (args := args) (heap := heap)
    cd.divide hf hc hx.den gate (ptr 0 (by decide)) (ptr 1 (by decide)) (ptr 2 (by decide))
    (coin_bytes h cd.layout ar) hx.coins
    (Numerator.after_den j.f u (numerator x) (denominator x) M)
    (Numerator.after_quo j.f u (numerator x) (denominator x) M)
    (fun l e => read l (e.elim (·.whole (by decide)) (fun h' =>
      h'.elim (·.whole (by decide)) (·.whole (by decide)))))
  refine ⟨z,?_,saved h cd.layout hx hf ar out⟩
  have seq := Quotient.Round.chain p lane (fun _ _ n => Numerator.after_other n)
    (fun _ _ n => Quotient.Result.after_frame hx.den
      (Numerator.after_num _ _ _ _ _) (Numerator.after_quo _ _ _ _ _) n)
  have eq : (fun l => Numerator.written j.f u l ∨
      Quotient.Result.written j.f u (numerator x) (denominator x) l) =
      Numerator.written j.f u := by
    funext l
    apply propext
    refine or_iff_left_of_imp fun e => ?_
    exact e.bound.imp_right .inl
  rw [← eq]
  exact seq

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
