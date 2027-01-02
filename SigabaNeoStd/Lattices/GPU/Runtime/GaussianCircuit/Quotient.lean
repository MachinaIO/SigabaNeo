import SigabaNeoStd.Circuit.Unsigned.Iterate
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Limit
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Registers

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire Word
variable {C : Context} {v : Input} {r : C.Input} {x cap n : ℕ} {q : Ratio}

abbrev Quot (C : Context) := Word C (128+128)
def quotBits (q : Ratio) := PublicDivision.pairBits 128 q.whole q.rem
def whole (z : Quot C) := ofWord (upper 128 128 z)
def remainder (z : Quot C) := ofWord (lower 128 128 z)

theorem split_quot {z : Quot C} (h : Valid v) (u : q.Valid v) (hz : z.bits r = quotBits q) :
    (whole z).read r = q.whole ∧ (remainder z).read r = q.rem := by
  have e := split_bits (m:=128) (n:=128) hz
  exact ⟨scalar e.1 u.1,scalar e.2 (u.2.trans_le (h.denom.2.trans (by decide)))⟩

private def advanceRatio (denom : ℕ) (z : Quot C) (bound : Word C 64) :=
  let a := whole z
  let t := (remainder z).shl 1
  let bitSet := (t.lt (lit denom)).inv
  let x := (a.shl 1).add (bit bitSet)
  let y := mux bitSet (t.sub (lit denom)) t
  Word.choose ((ofWord bound).lt a) z ((x.low 128).cat (y.low 128))

private theorem advanceRatio_eq {z : Quot C} {b : Word C 64}
    (h : Valid v) (u : q.Valid v) (hz : z.bits r = quotBits q)
    (hb : (b.bits r).toNat = cap) :
    (advanceRatio v.denom z b).bits r =
      quotBits (if cap < q.whole then q else q.twice v.denom) := by
  obtain ⟨ha,hr⟩ := split_quot h u hz
  simp only [advanceRatio,bits_choose,NatWire.test_lt,ha,read_ofWord,hb,decide_eq_true_eq]
  split
  · exact hz
  · simp only [bits_cat,bits_low,read_add,read_shl,read_mux,read_bit,read_sub,read_lit,
      Flag.test_inv,NatWire.test_lt,pow_one,ha,hr,← decide_not,not_lt,Nat.mul_comm q.whole,
      Nat.mul_comm q.rem,quotBits,PublicDivision.pairBits,Ratio.twice]

private def rounds (denom k : ℕ) (z : Quot C) (b : Word C 64) :=
  z.iterate b k (advanceRatio denom)

private theorem rounds_eq {z : Quot C} {b : Word C 64}
    (h : Valid v) (u : q.Valid v) (hc : cap < B)
    (hz : z.bits r = quotBits q) (hb : (b.bits r).toNat = cap) (n : ℕ) :
    (rounds v.denom n z b).bits r = quotBits (Ratio.shift v.denom cap q n) := by
  induction n generalizing z q with
  | zero => rw [Ratio.shift]; exact hz
  | succ n ih =>
    rw [rounds,Word.iterate_succ,Ratio.shift]
    have step : (z.share b (advanceRatio v.denom)).bits r =
        quotBits (if cap < q.whole then q else q.twice v.denom) := by
      apply share_eq
      intro E s y a hy ha
      exact advanceRatio_eq h u (hy.trans hz) ((congrArg BitVec.toNat ha).trans hb)
    split
    · rename_i big
      rw [ite_eq_left big] at step
      erw [ih u step]
      cases n with
      | zero => rfl
      | succ j => rw [Ratio.shift,ite_eq_left big]
    · rw [ite_eq_right ‹_›] at step
      exact ih (doubleBound h u (by omega)) step

private def fitsGates (prec : ℕ) (x : NatWire C) : Flag C :=
  if prec < 64 then ((NatWire.lit ((B-1)/2^prec)).lt x).inv else .lit false

private theorem fits_eq (v : Input) (x : NatWire C) (r : C.Input) :
    (fitsGates v.precision x).test r = v.fits (x.read r) := by
  unfold fitsGates Input.fits
  split <;> simp [*,← decide_not]

private def squareGates (prec : ℕ) (x : NatWire C) :=
  let y := if prec < 64 then mux (fitsGates prec x) (x.shl prec) x else x
  (y.low 64).share (.constant 0 0) fun a _ ↦ a.fullMul a (by decide)

private theorem square_eq (v : Input) (a : NatWire C) (r : C.Input) (b : a.read r < B) :
    ((squareGates v.precision a).bits r).toNat = v.square (a.read r) := by
  rw [squareGates,bits_share]
  erw [bits_fullMul]
  let y := if v.precision < 64 then mux (fitsGates v.precision a) (a.shl v.precision) a else a
  change ((y.low 64).bits r).toNat * ((y.low 64).bits r).toNat = _
  rw [bits_low,BitVec.toNat_ofNat,Input.square]
  split
  · rename_i e
    have fit := e
    simp only [Input.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
    have l : a.read r*2^v.precision < B :=
      ((Nat.le_div_iff_mul_le (by positivity)).mp fit.2).trans_lt (by decide)
    rw [show y = _ from ite_eq_left fit.1,read_mux,fits_eq,e,ite_eq_left rfl,
      read_shl,Nat.mod_eq_of_lt l]
  · rename_i e
    have no : y.read r = a.read r := by
      unfold y
      split
      · rw [read_mux,fits_eq,ite_eq_right e]
      · rfl
    rw [no,Nat.mod_eq_of_lt b]

def ratioGates (v : Input) (a b : NatWire C) : Quot C :=
  let q := PublicDivision.divide v.denom (squareGates v.precision a) 128
  q.shareThree (b.low 64) ((bit (fitsGates v.precision a)).low 1) fun z cap hit ↦
    Word.choose hit.asFlag z (rounds v.denom (min (2*v.precision) 192) z cap)

theorem ratio_eq (h : Valid v) (a b : NatWire C) (r : C.Input)
    (hx : a.read r < B) (hc : b.read r < B) :
    (ratioGates v a b).bits r = quotBits (v.ratio (a.read r) (b.read r)) := by
  have d : v.square (a.read r) < v.denom * 2^128 :=
    (squarePair_eq h hx).2.trans_le (Nat.le_mul_of_pos_left _ h.denom.1)
  have q := PublicDivision.divide_eq _ h.denom.1 (square_eq v a r hx) d
  apply shareThree_eq
  intro E s z cap hit hz hb he
  rw [bits_low,read_bit,fits_eq] at he
  rw [bits_low] at hb
  have eq : z.bits s = quotBits (.quotient (v.square (a.read r)) v.denom) := hz.trans q
  rw [bits_choose,asFlag_eq he,Input.ratio,Input.shifts]
  split
  · exact eq
  · rw [trim_shift h (ratioBound h hx) hc]
    exact rounds_eq h (ratioBound h hx) hc eq (by rw [hb,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc]) _

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
