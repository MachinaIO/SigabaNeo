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
  (z.add (mulConst h b)).clip 64

theorem offsetBits_eq (h : ℕ) (b : NatWire C) (w e : U64 C) (r : C.Input) :
    (offsetBits h b w e).read r =
      amount h (b.read r) (w.bits r).toNat (e.bits r).toNat := by
  have me : mask h < 2^64 := Nat.mod_lt _ (by decide)
  have sh : (w.bits r).toNat / 2^17 < 2^64 :=
    (Nat.div_le_self ..).trans_lt (w.bits r).isLt
  simp only [offsetBits,read_clip,read_add,read_ofWord,Gates.and_nat,Word.bits_constant,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt me,read_mulConst,amount]
  split <;> simp only [Gates.slice_nat,Nat.mod_eq_of_lt sh]

def displace (w : U64 C) (a : NatWire C) : NatWire C :=
  a.share (bit (testAt w 16)) fun x b ↦
    (mux (b.eq (lit 1)) (x.add (lit 1)) ((lit (2^64)).sub x)).clip 64

theorem displace_eq (w : U64 C) (a : NatWire C) (r : C.Input) :
    (displace w a).read r = delta (w.bits r).toNat (a.read r) := by
  apply read_share
  intro D s x b hx hb
  simp only [read_clip,read_mux,NatWire.test_eq,hb,read_bit,testAt_eq,read_add,
    read_sub,hx,read_lit,decide_eq_true_eq,Bool.toNat_eq_one,delta]
  split <;> rfl

abbrev Ticket (C : Context) := Word C 95
def code (o : Offer) := BitVec.ofNat 5 o.b ++
  (BitVec.ofNat 64 o.value ++ BitVec.ofNat 26 o.top.val)

/-- The bucket feeds the offset, validity test and ticket field. The sign
selection in `displace` also shares the entire offset calculation. -/
def issue (c : NatWire C) (h : ℕ) (w e : U64 C) : Ticket C :=
  c.wire.shareThree (first w 0 16).wire (w.cat e) fun y j z ↦
    let b := ofWord j
    let a := Word.upper 64 64 z
    let d := offsetBits h b a (Word.lower 64 64 z)
    let v := ((displace a d).add (ofWord y)).low 64
    (b.low 5).cat (Word.choose (b.lt (lit 16)) (v.cat (a.slice 38 26)) ((Word.constant 64 0).cat (.constant 26 0)))

theorem issue_eq (c : NatWire C) (h : ℕ) (w e : U64 C) (r : C.Input) :
    (issue c h w e).bits r = code (sample (c.read r) h (w.bits r).toNat (e.bits r).toNat) := by
  apply Word.shareThree_eq
  intro D s y j z hy hj hz
  rw [Word.bits_cat] at hz
  obtain ⟨hw,he⟩ := Word.split_bits hz
  have bucketPin : (ofWord j).read s = (first w 0 16).read r := congrArg BitVec.toNat hj
  have centerPin : (ofWord y).read s = c.read r := congrArg BitVec.toNat hy
  rw [Word.bits_cat,bits_low,Word.bits_choose,test_lt,bucketPin,read_lit,sample]
  cases hb : bucket (Candidate.bitsOf (w.bits r).toNat) with
  | none =>
    rw [miss (w:=w) (r:=r) (i:=0) (n:=16) rfl hb (by decide),
      ite_eq_right (by decide),Word.bits_cat,Word.bits_constant,Word.bits_constant]
    rfl
  | some b =>
    have hit' := hit (w:=w) (r:=r) (i:=0) (n:=16) rfl hb (Nat.zero_le _) b.isLt
    rw [hit',ite_eq_left (decide_eq_true b.isLt),Word.bits_cat,bits_low,read_add,
      displace_eq,offsetBits_eq,bucketPin,hit',centerPin,hw,he]
    have low (n : ℕ) : BitVec.ofNat 64 n = BitVec.ofNat 64 (n%2^64) := by
      apply BitVec.eq_of_toNat_eq
      simp
    have top : ((Word.upper 64 64 z).slice 38 26).bits s =
        BitVec.ofNat 26 (prefixOf (w.bits r).toNat).val := by
      apply BitVec.eq_of_toNat_eq
      rw [Gates.slice_nat,hw,BitVec.toNat_ofNat,prefixOf]
      simp
    rw [top,low]
    rfl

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
