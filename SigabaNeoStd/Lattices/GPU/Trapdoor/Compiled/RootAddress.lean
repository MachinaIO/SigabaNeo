import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.GPU.PTX.Block.Predicates
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootTable

/-! # Addresses and exponents of the forward and inverse root tables -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

open PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp Lachesis

variable {s : Shape} {dir tag key i : ℕ}

def tableCode (n tag dir key : ℕ) :=
  let test := AluOp.apply (.setp .ne 32 true) [dir,0]
  let b := AluOp.apply .selp [1,0,test]
  let t := AluOp.apply (.bfi 32) [tag,b,1,31]
  let stride := (IntOp.wide n 16+16)%2^64
  ((stride*extend t)%2^64+key)%2^64

def twice (n : ℕ) := AluOp.apply (.shl 32) [n,1]
def last (n : ℕ) := AluOp.apply (.or 32) [twice n,1]
def exponentCode (n dir i : ℕ) :=
  let test := AluOp.apply (.setp .eq 32 true) [dir,0]
  let inv := AluOp.apply (.sub 32) [twice n,i]
  AluOp.apply .selp [i,inv,test]

def atWord (p i : ℕ) := IntOp.disp ((p+IntOp.wide i 8)%2^64)

theorem twice_eq (h : s.Valid) : twice s.n = 2*s.n := by
  have hn := h.n_le
  change (s.n <<< 1)%2^32 = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm,show (2:ℕ)^1=2 by decide,Nat.mod_eq_of_lt (by omega)]

theorem last_eq (h : s.Valid) : last s.n = 2*s.n+1 := by
  have hn := h.n_le
  have e : 2*s.n ||| 1 = 2*s.n+1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    cases j with
    | zero => simp [Nat.testBit]
    | succ j =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_add_one,
        show (2*s.n+1)/2 = 2*s.n/2 by omega,show (1:ℕ)/2 = 0 by decide]
      simp
  change (twice s.n ||| 1)%2^32 = _
  rw [twice_eq h,e,Nat.mod_eq_of_lt (by omega)]

theorem exponent_eq (h : s.Valid) (hd : dir < 2) (hi : i < s.n) :
    exponentCode s.n dir i = exponent s dir i := by
  have ht : i ≤ 2*s.n := by omega
  have lt : 2*s.n-i < 2^32 := by have := h.n_le; omega
  have sub : AluOp.apply (.sub 32) [twice s.n,i] = 2*s.n-i := by
    change ofInt 32 ((twice s.n:ℤ)-i) = _
    rw [twice_eq h,← Int.natCast_sub ht,asNat,Nat.mod_eq_of_lt lt]
  dsimp only [exponentCode]
  rw [sub]
  have : dir = 0 ∨ dir = 1 := by omega
  rcases this with rfl|rfl <;> rfl

private theorem tag_eq (hd : dir < 2) (ht : tag < 66) :
    AluOp.apply (.bfi 32) [tag,dir,1,31] = 2*tag+dir := by
  have e : joinBits 1 tag dir = 2*tag+dir := by rw [joinBits,show (2:ℕ)^1=2 by decide,Nat.mod_eq_of_lt hd]
  have bound : joinBits 1 tag dir < 2^32 := by rw [e]; omega
  rw [← e,← Nat.mod_eq_of_lt bound]
  apply restoreBits
  intro j hj
  rw [joinBits_test]
  change (if 1 ≤ j ∧ j < 32 then tag.testBit (j-1) else dir.testBit j) = _
  split_ifs <;> first | rfl | omega

theorem tableCode_eq (h : s.Valid) (hd : dir < 2) (ht : tag < 66)
    (addr : key+offset s tag dir < 2^64) :
    tableCode s.n tag dir key = key+offset s tag dir := by
  have b : AluOp.apply .selp [1,0,AluOp.apply (.setp .ne 32 true) [dir,0]] = dir := by
    have : dir = 0 ∨ dir = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  have hn := h.n_le
  have len : s.n*16+16 = s.rootsSize := by unfold Shape.rootsSize; omega
  dsimp only [tableCode]
  rw [b,tag_eq hd ht,extend_eq (by omega),wide_eq (by omega) (by decide),
    Nat.mod_eq_of_lt (show s.n*16+16 < 2^64 by omega),len,Nat.mul_comm s.rootsSize,
    show (2*tag+dir)*s.rootsSize = offset s tag dir from rfl,
    Nat.mod_eq_of_lt (show offset s tag dir < 2^64 by omega),Nat.add_comm _ key,Nat.mod_eq_of_lt addr]

theorem atWord_eq {p : ℕ} (hi : i < 2^32) (addr : p+8*i < 2^64) : atWord p i = p+8*i := by
  rw [atWord,wide_eq hi (by decide),Nat.mul_comm i,Nat.mod_eq_of_lt addr,disp_eq addr]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
