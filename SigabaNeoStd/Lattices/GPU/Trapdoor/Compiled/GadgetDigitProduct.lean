import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitRatio
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetParameters

/-!
# Multiplying the signed remainder by the current weight

The unsigned high product in register 2261 is corrected by the product
of the high word of the sign-extended remainder and the weight. Both
words of the result survive the conversion at PC 2516.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open SigabaNeo.Lattices.GPU.Trapdoor Geometric
open LiftFix (Yields lo hi)
open Distance (Trace)
open Distance.Trace (block enter leave push)
open Column (Bounded weight)
open DigitConvert (negative word)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {γ : SymRegs}

variable {i : ℕ} {x : ℤ}

def written (r : ℕ) : Bool := r == 40 || (decide (2259 ≤ r) && decide (r ≤ 2385))

private def writes (r : ℕ) : Bool := decide (2259 ≤ r) && decide (r ≤ 2264)

def inputs (i : ℕ) (x : ℤ) : LiftFix.Words :=
  [(2256,normAt 2 (i+1)),(2257,2^(i+1)),(2248,lo x),(2252,hi x)]

def center (i : ℕ) (x : ℤ) := x * (2:ℤ)^(i+1)

def pieces (i : ℕ) (x : ℤ) := (2260,normAt 2 i)::DigitConvert.product (center i x)

theorem split_norm (i : ℕ) : normAt 2 (i+1) = normAt 2 i + 2^(i+1)*2^(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [normAt,pow_succ _ (i+1)]
    nth_rw 1 [ih]
    rw [normAt]
    ring

private theorem prev (h : i < 30) :
    (AluOp.sub 64).apply [normAt 2 (i+1),(AluOp.mulLo 64).apply [2^(i+1),2^(i+1)]] =
    normAt 2 i := by
  have a := normAt_lt Column.radix.base (weight i h)
  have e := split_norm i
  simp only [AluOp.apply,ofInt]
  omega

private theorem sign (h : -2^63 ≤ x ∧ x < 2^63) :
    hi x = (AluOp.shr 64 true).apply [lo x,63] := by
  rw [Distance.sign_mask h]
  unfold hi ofInt
  split <;> omega

theorem multiply (h : i < 30) (hx : Bounded (i+1) x) :
    Yields (block 2510 6) (inputs i x) (pieces i x) := by
  have room := abs_lt.mp (hx.size h)
  have hb : -2^63 ≤ x ∧ x < 2^63 := by omega
  have high := Distance.product_split hb ((weight i h).trans (show 2013265921 < 2^63 by decide))
  have low := Distance.product_low hb (2^(i+1))
  rw [← sign hb,Nat.cast_pow,Nat.cast_ofNat] at high
  rw [Nat.cast_pow,Nat.cast_ofNat] at low
  exact ⟨_,rfl,congrArg some (prev h),congrArg some low,congrArg some high,trivial⟩

theorem size (h : i < 30) (hx : Bounded (i+1) x) : x.natAbs < 2^41 := by
  have := hx.size h
  have := Int.natCast_natAbs x
  omega

theorem mag (i : ℕ) (x : ℤ) : (center i x).natAbs = x.natAbs * 2^(i+1) := by
  rw [center,Int.natAbs_mul,Int.natAbs_pow]
  rfl

def value (i : ℕ) (x : ℤ) := word (negative (center i x)) x.natAbs (i+1)
def converted (i : ℕ) (x : ℤ) (γ : SymRegs) :=
  (2333,u (value i x)) :: (2288,0) :: (2315,0) :: push (pieces i x) γ

theorem prepare (hc : (P.env t).code = gadget_kernel.body)
    (h : i < 30) (hx : Bounded (i+1) x)
    (live : ∀ a ∈ γ, written a.1 = false) (req : Distance.Trace.reads γ (inputs i x))
    (hs : Abs s 2510 γ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2601 (converted i x γ) := by
  have hD := normAt_lt Column.radix.base (weight i h)
  have hb := weight i h
  have hE : normAt 2 i < 2^64 := by have := split_norm i; omega
  have a := enter (P := P) (t := t) (R := R) (M := M) (N := N) (ρ := inputs i x) writes hs
    ⟨by omega,by omega,by unfold lo ofInt; omega,by unfold hi ofInt; omega,trivial⟩ req
  have b := a.more hc 6 rfl (multiply h hx)
  obtain ⟨z,l,hz⟩ := b.leave
    ⟨hE,by unfold lo ofInt; omega,by unfold hi ofInt; omega,trivial⟩ hs (by
      intro a ha
      have := live a ha
      simp only [writes,written,Bool.or_eq_false_iff,
        Bool.and_eq_false_iff,decide_eq_false_iff_not] at *
      omega)
  have c := enter (P := P) (t := t) (R := R) (M := M) (N := N)
    (ρ := DigitConvert.product (center i x)) DigitConvert.written hz
    ⟨by unfold lo ofInt; omega,by unfold hi ofInt; omega,trivial⟩ ⟨rfl,rfl,trivial⟩
  have d := DigitConvert.convertSigned hc c (mag i x) (size h hx) h
  obtain ⟨w,l',hw⟩ := d.leave ⟨DigitConvert.word_lt _ (size h hx) h,by decide,by decide,trivial⟩ hz (by
    intro a ha
    simp only [pieces,DigitConvert.product,push,List.mem_cons] at ha
    rcases ha with rfl|rfl|rfl|ha
    · rfl
    · rfl
    · rfl
    have := live a ha
    simp only [DigitConvert.written,written,Bool.or_eq_false_iff,Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at *
    exact ⟨this.1,by omega⟩)
  exact ⟨w,l.before l',hw⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
