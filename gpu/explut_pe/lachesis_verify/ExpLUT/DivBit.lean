import ExpLUT.DivisionMath

namespace ExpLUT
open Lachesis
set_option maxHeartbeats 3000000

/-- The high half of the shifted remainder, PCs 24–26 of signed_div. -/
def divH (h l : Nat) := AluOp.apply (.or 64) [shr l 63,shl h 1]

/-- The low half at PC 30, including limb selection and the masked shift.
    The high limb of the old remainder is used only by the comparison. -/
def divL (a b i _h l : Nat) :=
  let upper := AluOp.apply (.setp .gt 32 false) [i,127]
  let lower := AluOp.apply (.setp .gt 32 false) [i,63]
  let limb := sel a (sel b 0 lower) upper
  let pos := AluOp.apply (.and 32) [i,63]
  let bit := AluOp.apply (.and 64) [shr limb pos,1]
  AluOp.apply (.bfi 64) [l,bit,1,63]

def divTake (h u v c d : Nat) : Bool := decide (B/2 ≤ h ∨ mag c d ≤ mag u v)

private theorem pack_bits (n x : Nat) (f : Nat → Bool) (h : ∀ i < n, f i = x.testBit i) :
    ofBits n f = x % 2^n := by
  induction n with
  | zero => simp [ofBits, Nat.mod_one]
  | succ n ih =>
    have step : ofBits (n+1) f = if f n then ofBits n f + 2^n else ofBits n f := by
      simp [ofBits, List.range_succ]
    rw [step, ih (fun i hi => h i (by omega)), h n (by omega), pow_succ,
      Nat.mod_mul (a := 2^n) (b := 2), ← Nat.toNat_testBit]
    cases x.testBit n <;> simp

/-- A 63-bit insert at bit one puts the old low 63 bits above the new input bit. -/
theorem div_bfi (l bit : Nat) (hb : bit < 2) :
    AluOp.apply (.bfi 64) [l,bit,1,63] = (2*l+bit)%B := by
  change ofBits 64 (fun i => if 1 ≤ i ∧ i < 64 then l.testBit (i-1) else bit.testBit i) = _
  apply pack_bits
  intro i hi
  rw [show (2*l+bit).testBit i = _ from
    Nat.testBit_two_pow_mul_add l (show bit < 2^1 from hb) i]
  split_ifs <;> first | rfl | omega

theorem divH_eq (h l : Nat) (hl : l < B) :
    divH h l = (2*h + l / 2^63) % B := by
  change ((((l%B) >>> 63) ||| ((h <<< 1)%B))%B) = _
  rw [Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_comm]
  have a : h * 2^1 % B = 2^1 * (h % 2^63) := by unfold B; omega
  rw [a, ← Nat.two_pow_add_eq_or_of_lt (show l / 2^63 < 2^1 by unfold B at hl; omega)]
  unfold B
  omega

private theorem limb_select (a b i : Nat) (hi : i < 192) :
    sel a (sel b 0 (AluOp.apply (.setp .gt 32 false) [i,63]))
      (AluOp.apply (.setp .gt 32 false) [i,127]) =
      if 128 ≤ i then a else if 64 ≤ i then b else 0 := by
  simp [sel, AluOp.apply, Cmp.on, Cmp.test]
  split_ifs <;> omega

private theorem masked_shift (x i : Nat) (hx : x < B) :
    AluOp.apply (.and 64) [shr x (AluOp.apply (.and 32) [i,63]),1] =
      x / 2^(i%64) % 2 := by
  have pos : AluOp.apply (.and 32) [i,63] = i%64 := by
    change (i &&& (2^6-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [pos]
  have shift : shr x (i%64) = x / 2^(i%64) := by
    change (x%B) >>> Nat.min ((i%64)%2^32) 64 = _
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : i%64 < 2^32),
      show Nat.min (i%64) 64 = i%64 from Nat.min_eq_left (by omega), Nat.shiftRight_eq_div_pow]
  rw [shift]
  change (x / 2^(i%64) &&& (2^1-1)) % B = _
  rw [Nat.and_two_pow_sub_one_eq_mod, pow_one,
    Nat.mod_eq_of_lt (by unfold B; omega : x / 2^(i%64) % 2 < B)]

theorem divL_eq (a b i h l : Nat) (ha : a < B) (hb : b < B) (hi : i < 192) :
    divL a b i h l = (2*l + mag a b * B / 2^i % 2) % B := by
  have bound : (if 128 ≤ i then a else if 64 ≤ i then b else 0) < B := by split_ifs <;> omega
  unfold divL
  dsimp only
  rw [limb_select a b i hi, masked_shift _ i bound, div_input_bit a b i ha hb hi,
    div_bfi _ _ (by omega)]

private theorem div_pair_sub (u v c d : Nat) (hu : u < B) (hv : v < B)
    (hc : c < B) (hd : d < B) :
    let r := (mag u v + B*B - mag c d) % (B*B)
    r/B = subH u v c d ∧ r%B = sub v d := by
  dsimp only
  rw [subH, select, minus, minus]
  simp only [add, AluOp.apply, mag, B]
  unfold B at *
  split <;> constructor <;> omega

/-- One restoring step. Even when the remainder shift carries out of the high
    word, subtraction from the wrapped pair gives the specified residue. -/
theorem div_bit_step (a b c d i : Nat) (s : QDivState)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B)
    (hi : i < 192) (_hs : s.rem < B*B) :
    let h := s.rem/B
    let l := s.rem%B
    let u := divH h l
    let v := divL a b i h l
    let t := divTake h u v c d
    let s' := divStep (mag c d) (mag a b * B / 2^i % 2) s
    s'.rem/B = (if t then subH u v c d else u) ∧
    s'.rem%B = (if t then sub v d else v) ∧
    s'.out = (2*s.out + t.toNat)%(B*B) ∧ u < B ∧ v < B := by
  let h := s.rem/B
  let l := s.rem%B
  let u := divH h l
  let v := divL a b i h l
  let t := divTake h u v c d
  let bit := mag a b * B / 2^i % 2
  have uh : u = (2*h + l / 2^63) % B := divH_eq _ _ (Nat.mod_lt _ (by decide))
  have vl : v = (2*l + bit) % B := divL_eq a b i h l ha hb hi
  have hu : u < B := uh ▸ Nat.mod_lt _ (by decide : 0 < B)
  have hv : v < B := vl ▸ Nat.mod_lt _ (by decide : 0 < B)
  have pair : (2*s.rem + bit)%(B*B) = mag u v := by
    have hb' : bit < 2 := Nat.mod_lt _ (by decide)
    rw [uh, vl]
    unfold mag h l B
    omega
  have top : B*B ≤ 2*s.rem ↔ B/2 ≤ h := by unfold h B; omega
  have hq : (if B/2 ≤ h ∨ mag c d ≤ mag u v then 1 else 0) = t.toNat := by
    unfold t divTake
    split <;> simp_all only [decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
  change (divStep (mag c d) bit s).rem/B = (if t then subH u v c d else u) ∧
    (divStep (mag c d) bit s).rem%B = (if t then sub v d else v) ∧
    (divStep (mag c d) bit s).out = (2*s.out + t.toNat)%(B*B) ∧ u < B ∧ v < B
  simp only [divStep, top, pair, hq]
  refine ⟨?_, ?_, trivial, hu, hv⟩
  · simp only [t, divTake, decide_eq_true_eq]
    split
    · exact (div_pair_sub u v c d hu hv hc hd).1
    · unfold mag B; unfold B at hv; omega
  · simp only [t, divTake, decide_eq_true_eq]
    split
    · exact (div_pair_sub u v c d hu hv hc hd).2
    · unfold mag B; unfold B at hv; omega

#print axioms div_bfi
#print axioms divH_eq
#print axioms divL_eq
#print axioms div_bit_step
end ExpLUT
