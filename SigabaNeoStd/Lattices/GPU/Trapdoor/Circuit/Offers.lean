import SigabaNeoStd.Circuit.Unsigned.Fields
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Mask
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Candidate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Pass

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Offers
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Candidate
variable {C : Context} {r : C.Input} {w e : U64 C} {x y i n : ℕ}

def testAt (a : U64 C) (i : ℕ) : Flag C := (a.slice i 1).asFlag

@[simp] theorem testAt_eq (a : U64 C) (i : ℕ) (r : C.Input) :
    (testAt a i).test r = (a.bits r).toNat.testBit i := by
  apply Word.asFlag_eq
  apply BitVec.eq_of_toNat_eq
  rw [Gates.slice_nat,BitVec.toNat_ofNat,Nat.toNat_testBit]
  simp

/-- A priority encoder over the sixteen bucket bits. The final code denotes a miss. -/
def first (a : U64 C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 16
  | n+1 => mux (testAt a i) (lit i) (first a (i+1) n)

private theorem hit (hw : (w.bits r).toNat = x) {b : Fin 16}
    (h : bucket (Candidate.bitsOf x) = some b) (lo : i ≤ b.val) (hi : b.val < i+n) :
    (first w i n).read r = b.val := by
  obtain ⟨hb,hb'⟩ := (bucket_eq_some _ _).mp h
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [first,read_mux,testAt_eq,hw,read_lit]
    rcases lo.eq_or_lt with rfl|lt
    · exact ite_eq_left hb
    · have t : x.testBit i = false := hb' ⟨i,lt.trans b.isLt⟩ lt
      rw [t,ite_eq_right (by decide),ih (by omega) (by omega)]

private theorem miss (hw : (w.bits r).toNat = x)
    (h : bucket (Candidate.bitsOf x) = none) (hi : i+n ≤ 16) :
    (first w i n).read r = 16 := by
  induction n generalizing i with
  | zero => rw [first,read_lit]
  | succ n ih =>
    have t : x.testBit i = false := by
      by_contra hit'
      have : ∃ j, Candidate.bitsOf x j = true := ⟨⟨i,by omega⟩,by simpa [Candidate.bitsOf] using hit'⟩
      simp [bucket,this] at h
    rw [first,read_mux,testAt_eq,hw,t,ite_eq_right (by decide),ih (by omega)]

def offsetBits (h : ℕ) (b : NatWire C) (w e : U64 C) : NatWire C :=
  let a := if 2^21 < h then e else w.slice 17 64
  let z := ofWord (a.bitAnd (.constant 64 (mask h)))
  (z.add ((lit h).mul b)).clip 64

theorem offsetBits_eq (h : ℕ) (b : NatWire C) (w e : U64 C) (r : C.Input) :
    (offsetBits h b w e).read r =
      amount h (b.read r) (w.bits r).toNat (e.bits r).toNat := by
  have me : mask h < 2^64 := Nat.mod_lt _ (by decide)
  have sh : (w.bits r).toNat / 2^17 < 2^64 :=
    (Nat.div_le_self ..).trans_lt (w.bits r).isLt
  simp only [offsetBits,read_clip,read_add,read_ofWord,Gates.and_nat,Word.bits_constant,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt me,read_mul,read_lit,amount]
  split <;> simp only [Gates.slice_nat,Nat.mod_eq_of_lt sh]

def displace (w : U64 C) (a : NatWire C) : NatWire C :=
  (mux (testAt w 16) (a.add (lit 1)) ((lit (2^64)).sub a)).clip 64

theorem displace_eq (w : U64 C) (a : NatWire C) (r : C.Input) :
    (displace w a).read r = delta (w.bits r).toNat (a.read r) := by
  rw [displace,read_clip,read_mux,testAt_eq,read_add,read_sub,read_lit,read_lit,delta]
  split <;> rfl

abbrev Ticket (C : Context) := Word C 95
def pack (b : NatWire C) (v : U64 C) (p : Word C 26) : Ticket C :=
  (b.low 5).cat (v.cat p)

def code (o : Offer) := BitVec.ofNat 5 o.b ++
  (BitVec.ofNat 64 o.value ++ BitVec.ofNat 26 o.top.val)

def issue (c : NatWire C) (h : ℕ) (w e : U64 C) : Ticket C :=
  let b := first w 0 16
  let a := offsetBits h b w e
  let v := ((displace w a).add c).low 64
  Word.choose (b.lt (lit 16)) (pack b v (w.slice 38 26))
    (pack b (.constant 64 0) (.constant 26 0))

theorem issue_eq (c : NatWire C) (h : ℕ) (w e : U64 C) (r : C.Input) :
    (issue c h w e).bits r = code (sample (c.read r) h (w.bits r).toNat (e.bits r).toNat) := by
  rw [issue,Word.bits_choose,test_lt,read_lit,sample]
  cases hb : bucket (Candidate.bitsOf (w.bits r).toNat) with
  | none =>
    rw [miss (w:=w) (r:=r) (i:=0) (n:=16) rfl hb (by decide),ite_eq_right (by decide),pack,Word.bits_cat,Word.bits_cat,
      bits_low,miss (w:=w) (r:=r) (i:=0) (n:=16) rfl hb (by decide),Word.bits_constant,Word.bits_constant]
    rfl
  | some b =>
    have he := hit (w:=w) (r:=r) (i:=0) (n:=16) rfl hb (Nat.zero_le _) b.isLt
    rw [he,ite_eq_left (decide_eq_true b.isLt),pack,Word.bits_cat,Word.bits_cat,bits_low,bits_low,
      read_add,displace_eq,offsetBits_eq,he]
    simp only [code,prefixOf]
    congr 2
    · apply BitVec.eq_of_toNat_eq
      simp
    · apply BitVec.eq_of_toNat_eq
      rw [Gates.slice_nat,BitVec.toNat_ofNat,Nat.mod_mod]

def group (z : Ticket C) := (Word.upper 5 90 z).slice 0 64
def value (z : Ticket C) := Word.upper 64 26 (Word.lower 5 90 z)
def top (z : Ticket C) := Word.lower 64 26 (Word.lower 5 90 z)

theorem fields {z : Ticket C} {o : Offer} (hz : z.bits r = code o)
    (hb : o.b ≤ 16) (hv : o.value < 2^64) :
    ((group z).bits r).toNat = o.b ∧ ((value z).bits r).toNat = o.value ∧
      ((top z).bits r).toNat = o.top.val := by
  unfold code at hz
  obtain ⟨a,b⟩ := Word.split_bits (m:=5) (n:=90) hz
  obtain ⟨c,d⟩ := Word.split_bits (m:=64) (n:=26) b
  simp only [group,value,top,Gates.slice_nat,a,c,d,BitVec.toNat_ofNat,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt (show o.b < 2^5 by omega),Nat.mod_eq_of_lt (show o.b < 2^64 by omega),
    Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt o.top.isLt,and_self]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Offers
