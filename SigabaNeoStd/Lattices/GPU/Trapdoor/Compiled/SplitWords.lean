import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128

/-!
# Shifting and adding two signed register pairs
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem shifted (x : UInt64) {s : ℕ} (hs : s ≤ 30) :
    (shl64 x (u s)).toNat = 2^s * (x.toNat % 2^(64-s)) := by
  rw [shl64,toNat_ofNat_lt (by omega : s < 2^64),Nat.mod_eq_of_lt (by omega : s < 2^32),
    show Nat.min s 64 = s from Nat.min_eq_left (by omega),Nat.shiftLeft_eq,
    toNat_ofNat_lt (by omega : x.toNat * 2^s % 2^64 < 2^64),
    Nat.mul_comm,← Nat.mul_mod_mul_left,← pow_add,Nat.add_sub_of_le (by omega)]

theorem left (x : ℤ) {s : ℕ} (hs : s ≤ 30) :
    shl64 (u (lo x)) (u s) = u (lo (x*2^s)) := by
  apply UInt64.toNat_inj.mp
  rw [shifted _ hs,word_lo,word_lo]
  unfold lo
  interval_cases s <;> omega

theorem join (x : ℤ) {s : ℕ} (hs : s ≤ 30) :
    shl64 (u (hi x)) (u s) ||| shrw 64 (u (lo x)) (u (64-s)) = u (hi (x*2^s)) := by
  apply UInt64.toNat_inj.mp
  have hb : lo x / 2^(64-s) < 2^s := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le (by omega)]
    exact lo_lt x
  rw [UInt64.toNat_or,shifted _ hs,word_hi,word_hi,shrw,
    toNat_ofNat_lt (by omega : 64-s < 2^64),Nat.mod_eq_of_lt (by omega : 64-s < 2^32),
    show Nat.min (64-s) 64 = 64-s from Nat.min_eq_left (by omega),
    Nat.shiftRight_eq_div_pow,word_lo,Nat.mod_eq_of_lt (lo_lt _),
    toNat_ofNat_lt ((Nat.div_le_self _ _).trans_lt (lo_lt _)),← Nat.two_pow_add_eq_or_of_lt hb]
  unfold hi lo
  interval_cases s <;> omega

private abbrev widen := AluOp.cvt 128 64 false
private abbrev cut := AluOp.cvt 64 128 false

def bottom (x y : ℤ) :=
  (AluOp.add 128).apply [widen.apply [lo y],widen.apply [lo x]]

def top (x y : ℤ) :=
  (AluOp.add 128).apply [widen.apply [hi y],(AluOp.add 128).apply
    [widen.apply [hi x],(AluOp.setp .ge 128 false).apply [bottom x y,2^64]]]

theorem addWords (x y : ℤ) :
    cut.apply [bottom x y] = lo (x+y) ∧ cut.apply [top x y] = hi (x+y) := by
  simp only [bottom,top,AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
