import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Hint
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCorrection

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Estimate
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! A speculative signed floor is checked by subtracting the exact 192-bit
products. The two conditional corrections share the intermediate pair. -/
open Compiled Compiled.Gadget
variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p}

def negateIf (negative : Flag C) (x : NatWire C) :=
  x.wire.share (NatWire.bit negative |>.low 1) fun z n ↦
    (mux n.asFlag ((lit (2^192)).sub (ofWord z)) (ofWord z)).low 192

private theorem neg_eq (n : Flag C) (x : NatWire C) (r : C.Input) (h : x.read r < 2^192) :
    (ofWord (negateIf n x)).read r = Stage.encoded (n.test r) (x.read r) := by
  rw [read_ofWord,negateIf]
  apply Gates.share_nat
  intro D d z b hz hb
  have hb' := BitVec.eq_of_toNat_eq hb
  rw [bits_low,read_bit] at hb'
  rw [bits_low,BitVec.toNat_ofNat,read_mux,Word.asFlag_eq hb',read_sub,read_ofWord,read_lit,hz]
  change (if n.test r then 2^192-x.read r else x.read r)%2^192 = _
  rw [Stage.encoded]
  split <;> simp only [Nat.mod_eq_of_lt h]

def sign (c : Word C 128) := (IntWire.signed 128 (ofWord c)).lt (.const 0)
def size (c : Word C 128) := (IntWire.signed 128 (ofWord c)).magnitude.low 128

theorem sign_eq {c : Word C 128} (hc : (c.bits r).toNat = s.numerator) :
    (sign c).test r = decide (s.center < 0) := by
  rw [sign,IntWire.test_lt,Scratch.signed_eq,read_ofWord,hc,IntWire.read_const]; rfl

theorem size_eq {c : Word C 128} (hc : (c.bits r).toNat = s.numerator) :
    ((size c).bits r).toNat = s.magnitude := by
  rw [size,bits_low,BitVec.toNat_ofNat,IntWire.read_magnitude,Scratch.signed_eq,read_ofWord,hc]
  exact Nat.mod_eq_of_lt s.magnitude_lt

def remainder (c : Word C 128) (q : U64 C) (f d : ℕ) :=
  let lhs := ofWord (negateIf (sign c) ((ofWord (size c)).mul (lit f)))
  let v := ofWord q
  let abs := mux (v.lt (lit (2^63))) v ((lit (2^64)).sub v)
  let rhs := ofWord (negateIf ((IntWire.signed 64 v).lt (.const 0)) ((lit d).mul abs))
  (((lhs.add (lit (2^192))).sub rhs).low 192)

theorem remainder_eq {c : Word C 128} {q : U64 C} (h : s.Valid)
    (hc : (c.bits r).toNat = s.numerator) (hq : (q.bits r).toNat = s.guess) :
    ((remainder c q s.factor s.divisor).bits r).toNat = s.remainder := by
  have hu := Nat.mul_lt_mul_of_lt_of_lt s.magnitude_lt h.factor_lt
  have hv := Nat.mul_lt_mul_of_lt_of_lt h.divisor_range.2 (Signed.magnitude_lt s.guess_lt)
  unfold remainder
  rw [bits_low,BitVec.toNat_ofNat,read_sub,read_add,read_lit,neg_eq,neg_eq]
  · simp only [sign_eq hc,IntWire.test_lt,Scratch.signed_eq,IntWire.read_const,read_mul,
      read_lit,read_mux,test_lt,read_sub,read_ofWord,size_eq hc,hq,decide_eq_true_eq]
    rfl
  · simp only [read_mul,read_lit,read_mux,test_lt,read_sub,read_ofWord,hq,decide_eq_true_eq]
    exact hv
  · rw [read_mul,read_lit,read_ofWord,size_eq hc];exact hu

abbrev Pair (C : Context) := Word C (64+192)
def pair (q u : NatWire C) : Pair C := (q.low 64).cat (u.low 192)
def code (v : ℕ × ℕ) := BitVec.ofNat 64 v.1 ++ BitVec.ofNat 192 v.2

def down (q u : NatWire C) (d : ℕ) : Pair C :=
  Word.choose (u.lt (lit (2^191))) (pair q u)
    (pair ((q.add (lit (2^64-1))).clip 64) ((u.add (lit d)).clip 192))

theorem down_eq (q u : NatWire C) (d : ℕ) (r : C.Input) :
    (down q u d).bits r = code (Stage.adjustDown (q.read r) (u.read r) d) := by
  simp only [down,Word.bits_choose,test_lt,read_lit,decide_eq_true_eq,Stage.adjustDown]
  split <;> simp only [pair,Word.bits_cat,bits_low,read_clip,read_add,read_lit,code]

def up (q u : NatWire C) (d : ℕ) : Pair C :=
  Word.choose ((u.lt (lit (2^191))).inv.or (u.lt (lit d))) (pair q u)
    (pair ((q.add (lit 1)).clip 64) (((u.add (lit (2^192))).sub (lit d)).clip 192))

theorem up_eq (q u : NatWire C) (d : ℕ) (r : C.Input) :
    (up q u d).bits r = code (Stage.adjustUp (q.read r) (u.read r) d) := by
  simp only [up,Word.bits_choose,Flag.test_or,Flag.test_inv,test_lt,read_lit,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    Nat.not_lt,Stage.adjustUp]
  split <;> simp only [pair,Word.bits_cat,bits_low,read_clip,read_add,read_sub,read_lit,code]

def correct (c : Word C 128) (q : U64 C) (f d : ℕ) : Pair C :=
  q.share (remainder c q f d) fun x y ↦
    (down (ofWord x) (ofWord y) d).share (.constant 0 0) fun z _ ↦
      up (ofWord (Word.upper 64 192 z)) (ofWord (Word.lower 64 192 z)) d

theorem correct_eq {c : Word C 128} {q : U64 C} (h : s.Valid)
    (hc : (c.bits r).toNat = s.numerator) (hq : (q.bits r).toNat = s.guess) :
    (correct c q s.factor s.divisor).bits r = code s.corrected := by
  unfold correct
  apply Word.share_eq
  intro D d x y hx hy
  apply Word.share_eq
  intro E e z _ hz _
  rw [down_eq,read_ofWord,hx,hq,read_ofWord,hy,remainder_eq h hc hq] at hz
  obtain ⟨a,b⟩ := Word.split_bits (m:=64) (n:=192) hz
  have l := Stage.adjust_bounds s.guess_lt
    (show s.remainder < 2^192 from Nat.mod_lt _ (by decide)) s.divisor
  rw [up_eq,Word.scalar a l.1,Word.scalar b l.2]
  rfl

abbrev Seed (C : Context) := Word C (1+(64+192))
def seedCode (b : Stage p) : BitVec (1+(64+192)) :=
  if b.outside then 0 else BitVec.ofNat 1 1 ++ code b.corrected

def seed (factor divisor : ℕ) (c : Word C 128) : Seed C :=
  c.share (quotient (size c) factor divisor) fun x v ↦
    Word.choose (reject v) (.constant _ 0)
      ((Word.constant 1 1).cat (((floor64 (sign x) v).low 64).share x fun q y ↦
        correct y q factor divisor))

theorem seed_eq {c : Word C 128} (h : s.Valid) (hc : (c.bits r).toNat = s.numerator) :
    (seed s.factor s.divisor c).bits r = seedCode s := by
  obtain ⟨x,e,hv⟩ := quotient_eq h (size_eq hc)
  unfold seed
  apply Word.share_eq
  intro D d a v ha hy
  have he := hv.copy hy
  have ea : (a.bits d).toNat = s.numerator := by rw [ha,hc]
  rw [Word.bits_choose,reject_eq e he,seedCode]
  split
  · rw [Word.bits_constant];rfl
  rename_i ok
  rw [Word.bits_cat,Word.bits_constant]
  congr 1
  apply Word.share_eq
  intro E t q y hq hy'
  rw [bits_low,floor64_eq e he (sign_eq ea) ok] at hq
  exact correct_eq h (by rw [hy',ea]) (by rw [hq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt s.guess_lt])

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Estimate
