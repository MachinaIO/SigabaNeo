import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bucket
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signed

/-! # Runtime candidate formation for the white and gadget samplers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


structure Offer where
  b : ℕ
  value : ℕ
  top : PrefixBits

def prefixOf (w : ℕ) : PrefixBits := ⟨w/2^38 % 2^26,Nat.mod_lt _ (by decide)⟩
def mask (h : ℕ) := (h+(2^64-1)) % 2^64

def amount (h b w e : ℕ) :=
  let r := if 2^21 < h then e else w/2^17
  ((r &&& mask h) + h*b) % 2^64

def delta (w a : ℕ) := if w.testBit 16 then (a+1)%2^64 else (2^64-a)%2^64

def sample (c h w e : ℕ) : Offer :=
  match bucket (bitsOf w) with
  | none => ⟨16,0,0⟩
  | some b => ⟨b.val,(delta w (amount h b.val w e)+c)%2^64,prefixOf w⟩

variable {c h w e x : ℕ}

theorem sample_bound (c h w e : ℕ) :
    (sample c h w e).b ≤ 16 ∧ (sample c h w e).value < 2^64 := by
  unfold sample
  split
  · exact ⟨le_rfl,by decide⟩
  · rename_i i _
    exact ⟨i.isLt.le,Nat.mod_lt _ (by decide)⟩

theorem top_lt (w : ℕ) : (prefixOf w).val < 2^26 := (prefixOf w).isLt

def left (w : ℕ) : ℕ := (AluOp.setp .eq 64 true).apply [(AluOp.and 64).apply [w,65536],0]

def pre (w : ℕ) : ℕ := (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [w,38]]

theorem left_eq (w : ℕ) : left w = if w.testBit 16 then 0 else 1 := by
  have e : (AluOp.and 64).apply [w,65536] = (w.testBit 16).toNat * 2^16 := by
    change (w &&& 2^16) % 2^64 = _
    rw [Nat.and_two_pow]
    cases w.testBit 16 <;> rfl
  unfold left
  rw [e]
  cases w.testBit 16 <;> rfl

theorem pre_eq {w : ℕ} (hw : w < 2^64) : pre w = (prefixOf w).val := by
  change (w % 2^64) >>> 38 % 2^64 % 2^32 = w/2^38 % 2^26
  rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
  omega

def offset (h w e wide : ℕ) :=
  (AluOp.and 64).apply [choose e ((AluOp.shr 64 false).apply [w,17]) wide,mask h]

def flag (h : ℕ) := (AluOp.setp .gt 64 false).apply [h,2^21]

def side (w a : ℕ) :=
  choose ((AluOp.neg 64).apply [a]) ((AluOp.add 64).apply [a,1]) (left w)

theorem flag_eq (hh : h < 2^64) : flag h = bit (decide (2^21 < h)) := by
  simp only [flag,bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt (by decide : 2^21 < 2^64),Int.ofNat_lt]

theorem doubleFlag (hh : h < 2^64) :
    AluOp.apply (.setp .gt 64 false) [h,4194305] = flag (h/2) := by
  rw [flag_eq (by omega)]
  have p : (4194305:ℕ) < h ↔ 2^21 < h/2 := by omega
  simp only [bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt (by decide : 4194305 < 2^64),Int.ofNat_lt,p]

theorem amount_eq (hh : h < 2^64) (hw : w < 2^64) {b : Fin 16}
    (hit : bucket (bitsOf w) = some b) (e : ℕ) :
    (AluOp.add 64).apply [offset h w e (flag h),
      (AluOp.mulLo 64).apply [h, extend (scan w)]] = amount h b.val w e := by
  have high : ((AluOp.shr 64 false).apply [w,17]) = w/2^17 := by
    change (w % 2^64) >>> 17 = _
    rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
  rw [offset,high,flag_eq hh,choose_eq,scan_some hit,extend_eq (b.isLt.trans (by decide))]
  change (((_ &&& mask h) % 2^64) + (h*b.val)%2^64)%2^64 = _
  simp only [decide_eq_true_eq,amount, Nat.mod_add_mod, Nat.add_mod_mod]

theorem side_eq (w : ℕ) (hx : x < 2^64) : side w x = delta w x := by
  rw [side,left_eq,delta]
  cases w.testBit 16
  · change ofInt 64 (-(x:ℤ)) = (2^64-x)%2^64
    unfold ofInt
    omega
  · rfl

theorem signed_eq (hh : h < 2^64) (hw : w < 2^64) {b : Fin 16}
    (hit : bucket (bitsOf w) = some b) (e : ℕ) :
    side w ((AluOp.add 64).apply [offset h w e (flag h),
      (AluOp.mulLo 64).apply [h,extend (scan w)]]) = (sample 0 h w e).value := by
  have lt : amount h b.val w e < 2^64 := Nat.mod_lt _ (by decide)
  rw [amount_eq hh hw hit,side_eq _ lt,sample,hit]
  simp [delta]
  split <;> simp

theorem abs_eq (hx : x < 2^64) :
    (AluOp.max 64 true).apply [x,(AluOp.neg 64).apply [x]] = Signed.magnitude x := by
  rw [← Signed.absolute_eq hx]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate
