import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Arithmetic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Circuit.Unsigned.Barrel
import SigabaNeoStd.Circuit.Unsigned.Bind
import SigabaNeoStd.Lattices.GPU.Trapdoor.Rounding

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.RoundEven
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! Round a nonnegative ratio to a 53-bit significand. The divisor is a
public parameter. A priority encoder and barrel shifts select the spacing.
The sticky information is the exact remainder, including the bits below
the fixed binary point. -/

open Double Gates.Binary
set_option exponentiation.threshold 2400
variable {C : Context} {r : C.Input} {x y : ℝ} {d k a : ℕ}

def increment (m g z : NatWire C) : NatWire C :=
  ofWord (m.wire.shareThree g.wire z.wire fun q den twice ↦
    (bit (((ofWord den).lt (ofWord twice)).or
      (((ofWord twice).eq (ofWord den)).and (((ofWord q).clip 1).eq (lit 1))))).low 1)

private theorem increment_eq (m g z : NatWire C) (s : C.Input) :
    (increment m g z).read s = if g.read s < z.read s ∨
      (z.read s = g.read s ∧ m.read s%2 = 1) then 1 else 0 := by
  unfold increment
  rw [read_ofWord]
  have e : ∀ b : Bool, (BitVec.ofNat 1 b.toNat).toNat = b.toNat := by decide
  have f : ∀ (p : Prop) [Decidable p], (decide p).toNat = if p then 1 else 0 := by
    intro p hp; by_cases h : p <;> simp [h]
  rw [← f, ← e]
  apply congrArg BitVec.toNat
  apply Word.shareThree_eq
  intro E t q b u hq hb hu
  simp only [bits_low,read_bit,Flag.test_or,Flag.test_and,test_lt,NatWire.test_eq,read_clip,
    read_ofWord,read_lit,hq,hb,hu,pow_one]
  rfl

def finish (u m t : NatWire C) (d : ℕ) : Value C :=
  let g := (lit d).shlBy t 1036
  let z := (u.sub ((m.mul (lit d)).shlBy t 1036)).shl 1
  ((m.add (increment m g z)).shlBy t 1036).low 1152

private theorem finish_eq {u m t : NatWire C}
    (hu : u.read r = a) (hm : m.read r = a/(d*2^k))
    (ht : t.read r = k) (hk : k ≤ 1036) :
    (finish u m t d).bits r = BitVec.ofNat 1152 (evenQuotient a (d*2^k)*2^k) := by
  have lim : t.read r ≤ 1036 := ht.trans_le hk
  rw [finish,bits_low,read_shlBy lim,read_add,increment_eq,read_shlBy lim,read_lit,
    read_shl,read_sub,read_shlBy lim,read_mul,read_lit,hu,ht,hm,mul_assoc,
    ← Nat.mod_eq_sub_div_mul,pow_one,Nat.mul_comm (a % _)]
  rfl

def shift (q : NatWire C) := ((q.bitLength 1152).sub (lit 53)).low 11

def out (v : NatWire C) (d : ℕ) : Value C :=
  v.wire.share (.constant 0 0) fun x _ ↦
    x.share (((ofWord x).div d).low 1152) fun u q ↦
      u.shareThree q (shift (ofWord q)) fun w z t ↦
        w.shareThree (((ofWord z).shrBy (ofWord t) 1036).low 53) t fun b m j ↦
          finish (ofWord b) (ofWord m) (ofWord j) d

private theorem out_bits {v : NatWire C} (hv : v.read r = a) (hq : a/d < 2^1152)
    (ht : (if a/d = 0 then 0 else (a/d).log2+1) - 53 = k)
    (hk : k ≤ 1036) (hm : a/(d*2^k) < 2^53) :
    (out v d).bits r = BitVec.ofNat 1152 (evenQuotient a (d*2^k)*2^k) := by
  unfold out
  apply Word.share_eq
  intro D s u _ hu _
  have h : (ofWord u).read s = a := by rw [read_ofWord,hu]; exact hv
  apply Word.share_eq
  intro E t w q hw hq'
  rw [bits_low,read_div,h] at hq'
  have e := Word.scalar hq' hq
  apply Word.shareThree_eq
  intro F l b z j hb hz hj
  rw [shift,bits_low,read_sub,read_bitLength _ _ _ (e.trans_lt hq),read_lit,e,ht] at hj
  have hj' := Word.scalar hj (by omega)
  have ez : (ofWord z).read l = a/d := by rw [read_ofWord,hz];exact e
  apply Word.shareThree_eq
  intro G o i m p hi hms hp
  rw [bits_low,read_shrBy (hj'.trans_le hk),ez,hj',Nat.div_div_eq_div_mul] at hms
  apply finish_eq _ (Word.scalar hms hm) _ hk
  · rw [read_ofWord,hi,hb,hw]; exact h
  · rw [read_ofWord,hp]; exact hj'

private theorem normBounds (hx : 0 < x) {b : ℕ} (hb : 0 < b)
    (h : (a:ℝ)/b = x/ulp x) : 2^52 ≤ a/b ∧ a/b < 2^53 := by
  have p : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · have t : (2:ℝ)^52 ≤ (a:ℝ)/b := by
      rw [h,le_div_iff₀ (ulp_pos _),mul_comm];exact ulp_le hx
    rw [Nat.le_div_iff_mul_le hb]
    exact_mod_cast (le_div_iff₀ p).mp t
  · have t : (a:ℝ)/b < 2^53 := by
      rw [h,div_lt_iff₀ (ulp_pos _),mul_comm];exact lt_ulp x
    rw [Nat.div_lt_iff_lt_mul hb]
    exact_mod_cast (div_lt_iff₀ p).mp t

theorem correct {v : NatWire C} (hd : 0 < d) (h : (v.read r:ℝ)/d = x*2^576)
    (hx : InRange x) (hy : Nearest x y) : Has r (out v d) y := by
  rcases hx with hx|⟨hl,hu⟩
  · have z : v.read r = 0 := by
      rw [hx,zero_mul,div_eq_zero_iff] at h
      exact_mod_cast h.resolve_right (by positivity)
    have e := hy 0 1 (by decide) (by simp [hx])
    have b := out_bits (r:=r) (d:=d) (k:=0) z (by simp) (by simp) (by decide) (by simp)
    rw [Has,b,e]
    simp [evenQuotient]
  obtain ⟨k,_,hk,hs⟩ := spacing hl hu 576 (by decide)
  have hb : 0 < d*2^k := by positivity
  have he : (v.read r:ℝ)/(↑(d*2^k:ℕ)) = x/ulp x := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div,h,hs,
      mul_div_mul_right _ _ (by positivity)]
  obtain ⟨lo,hi⟩ := normBounds ((by positivity : (0:ℝ) < 1/2^512).trans_le hl) hb he
  have lm := hi
  rw [← Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le (by positivity),← pow_add] at lo
  rw [← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by positivity),← pow_add] at hi
  have ne : v.read r/d ≠ 0 := (lt_of_lt_of_le (by positivity) lo).ne'
  have ht := (Nat.log2_lt ne).mpr hi
  have lt := (Nat.le_log2 ne).mpr lo
  have u : 2^(53+k) ≤ (2:ℕ)^1152 := Nat.pow_le_pow_right (by decide) (by omega)
  have e := out_bits (r:=r) rfl (hi.trans_le u)
    (by rw [ite_eq_right ne];omega) hk lm
  have em : evenQuotient (v.read r) (d*2^k) ≤ 2^53 := by
    unfold evenQuotient; split <;> omega
  have b : evenQuotient (v.read r) (d*2^k)*2^k < 2^1152 := by
    have t := Nat.mul_le_mul_right (2^k) em
    rw [← pow_add] at t
    exact t.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [Has,e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,hs,hy _ _ hb he,mul_assoc]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.RoundEven
