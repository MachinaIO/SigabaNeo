import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitAlign

/-!
# Exponent adjustment and sign insertion for a signed digit numerator

PC 2583 converts the normalized 64-bit significand. The raw exponent is
adjusted by 64 minus the leading-zero count. The sign is inserted in the
high word on both paths, including the path for zero.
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

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp)
open LiftConvert (join high low mask widen32)

def signBit (neg : Bool) : ℕ := if neg then 2^31 else 0

private theorem convert (hn : 0 < n) (small : n < 2^41) :
    Yields (block 2583 1) (ready n d sign) [(2317,raw n),(2302,count n d),(2271,sign),(2288,0),(2315,0)] := by
  obtain ⟨ok,value⟩ := raw_eq hn small
  let regs : Words := (2317,(convertOp .rn).apply [significand n]) :: ready n d sign
  refine ⟨regs,?_,congrArg some value,rfl,rfl,rfl,rfl,trivial⟩
  change (bif true && ((convertOp .rn).unspec [significand n]).isNone then some regs else none) = _
  rw [ok]
  rfl

private theorem highWord (h : x < 2^64) :
    (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [x,32]] = x / 2^32 := by
  rw [high h,low (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem delta (k : ℕ) (hk : k < 128) :
    (AluOp.sub 32).apply [67108864,(AluOp.shl 32).apply [k,20]] =
    ofInt 32 (67108864 - ((k * 2^20 : ℕ):ℤ)) := by
  have a : (AluOp.shl 32).apply [k,20] = k * 2^20 := by
    change (k <<< 20) % 2^32 = _
    rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  rw [a]
  rfl

private theorem exponent (hn : 0 < n) (small : n < 2^41) (hd : d ≤ 30) :
    (AluOp.add 32).apply
      [ofInt 32 (67108864 - ((count n d * 2^20 : ℕ):ℤ)),raw n / 2^32] =
      magnitude n d / 2^32 := by
  change (ofInt 32 _ + raw n / 2^32) % 2^32 = _
  have := bits hn small
  have := mantissa_range hn small
  unfold ofInt count raw magnitude
  omega

private theorem adjust (hn : 0 < n) (small : n < 2^41) (hd : d ≤ 30) :
    Yields (block 2584 10) [(2317,raw n),(2302,count n d),(2271,sign),(2288,0),(2315,0)]
      [(2316,magnitude n d),(2271,sign),(2288,0),(2315,0)] := by
  have hu := mantissa_range hn small
  have hr : raw n < 2^64 := by unfold raw; omega
  have hm := magnitude_lt hn small hd
  have e : (AluOp.bfi 64).apply
      [(AluOp.cvt 64 32 false).apply [(AluOp.add 32).apply
        [(AluOp.sub 32).apply [67108864,(AluOp.shl 32).apply [count n d,20]],
          (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [raw n,32]]]],
       (AluOp.and 64).apply [raw n,4294967295],32,32] = magnitude n d := by
    rw [delta _ (by unfold count; omega),highWord hr,exponent hn small hd,
      widen32 (by omega),mask hr,join (by omega) (by omega)]
    unfold magnitude raw
    omega
  exact ⟨_,rfl,congrArg some e,rfl,rfl,rfl,trivial⟩

private theorem insert (neg : Bool) (h : x < 2^63) :
    (AluOp.or 32).apply [signBit neg,x / 2^32] =
      (if neg then 2^31 else 0) + x / 2^32 := by
  cases neg
  · exact (orZero (by omega)).trans (Nat.zero_add _).symm
  · exact LiftConvert.sign (by omega)

private theorem finish (neg : Bool) (h : x < 2^63) :
    Yields (block 2594 7) [(2316,x),(2271,signBit neg),(2288,0),(2315,0)] [(2333,f64.sign neg + x),(2288,0),(2315,0)] := by
  have e : (AluOp.bfi 64).apply
      [(AluOp.cvt 64 32 false).apply [(AluOp.or 32).apply [signBit neg,
        (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [x,32]]]],
        (AluOp.and 64).apply [x,4294967295],32,32] = f64.sign neg + x := by
    have hi : (if neg then 2^31 else 0) + x / 2^32 < 2^32 := by split <;> omega
    rw [highWord (by omega),insert neg h,widen32 hi,mask (by omega),join hi (by omega),sign_eq]
    split <;> omega
  exact ⟨_,rfl,congrArg some e,rfl,rfl,trivial⟩

theorem convertAbs (hc : (P.env t).code = gadget_kernel.body)
    {neg : Bool} {a b c : ℕ} (r : Trace P t R M N written s 2551 (limbs a b c (signBit neg)))
    (ha : a < 2^32) (hb : b < 2^32) (ht : c < 2^32)
    (pack : n * 2^d = a + b * 2^32 + c * 2^64)
    (small : n < 2^41) (hd : d ≤ 30) (zero : n = 0 → neg = false) :
    Trace P t R M N written s 2601 [(2333,word neg n d),(2288,0),(2315,0)] := by
  obtain ⟨x,y,z,o,r1,h⟩ := select hc r ha hb ht pack
  rcases h with h | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have hn : 0 < n := by
      by_contra! hn
      have := h.packed
      have := h.hi
      rw [show n = 0 by omega,Nat.zero_mul,Nat.zero_mul] at *
      omega
    have r2 := align hc r1 h hn small hd
    have r3 := r2.more hc 1 rfl (convert hn small)
    have r4 := r3.more hc 10 rfl (adjust hn small hd)
    rw [word,ite_eq_right hn.ne']
    exact r4.more hc 7 rfl (finish neg (magnitude_lt hn small hd))
  · obtain rfl := zero rfl
    exact (skip hc r1).more hc 7 rfl (finish false (by decide : 0 < 2^63))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
