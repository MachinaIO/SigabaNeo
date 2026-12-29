import PE.ExpLUT.Impl.TableMain

/-!
# The stream of the `TableParse` machine

The words of the stream at position `p` of the word `W` cut at `l` (`atP`): the rest of `W`,
the countdown `l - p` modulo `2^Wl`, the passed cut `l < p`, the short word `min l |W| < p` and
the last bit read. One read moves the stream from `p` to `p + 1` (`rdS_atP`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

/-- The countdown at position `p`: `l - p` modulo `2^Wl`. -/
def lcAt (Wl l p : ℕ) : List Bool := Component.bitsBE Wl ((l + (2 ^ Wl - p % 2 ^ Wl)) % 2 ^ Wl)

/-- The last bit read before position `p`. -/
def lastBit (w : List Bool) : ℕ → Bool
  | 0 => false
  | p + 1 => TableSpec.rd w p

/-- The stream at position `p`. -/
def atP (W : List Bool) (l Wl : ℕ) (m : MS) (p : ℕ) : MS :=
  { m with
    wc := W.drop p
    lc := lcAt Wl l p
    e := decide (l < p)
    sh := decide (min l W.length < p)
    x1 := lastBit (W.take l) p }

theorem length_lcAt (Wl l p : ℕ) : (lcAt Wl l p).length = Wl := Component.length_bitsBE _ _

theorem bitsVal_lcAt (Wl l p : ℕ) :
    bitsVal (lcAt Wl l p) = (l + (2 ^ Wl - p % 2 ^ Wl)) % 2 ^ Wl := by
  rw [lcAt, bitsVal_bitsBE, Nat.mod_mod]

theorem lcAt_spec (Wl l q : ℕ) : (bitsVal (lcAt Wl l q) + q) % 2 ^ Wl = l % 2 ^ Wl := by
  rw [bitsVal_lcAt]
  have hpos : 0 < 2 ^ Wl := Nat.two_pow_pos _
  have h1 := Nat.mod_lt q hpos
  have hq := Nat.mod_add_div q (2 ^ Wl)
  rw [Nat.mod_add_mod]
  rw [show l + (2 ^ Wl - q % 2 ^ Wl) + q = l + 2 ^ Wl * (1 + q / 2 ^ Wl) by
    rw [Nat.mul_add, Nat.mul_one]; omega]
  rw [Nat.add_mul_mod_self_left]

theorem eq_lcAt {Wl l q : ℕ} {x : List Bool} (hx : x.length = Wl)
    (h : (bitsVal x + q) % 2 ^ Wl = l % 2 ^ Wl) : x = lcAt Wl l q := by
  refine eq_of_bitsVal_eq (by rw [hx, length_lcAt]) ?_
  have h2 := lcAt_spec Wl l q
  have hm : bitsVal x ≡ bitsVal (lcAt Wl l q) [MOD 2 ^ Wl] :=
    Nat.ModEq.add_right_cancel' q (h.trans h2.symm)
  have l1 := bitsVal_lt x
  have l2 := bitsVal_lt (lcAt Wl l q)
  rw [hx] at l1
  rw [length_lcAt] at l2
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at hm

/-- The countdown decremented. -/
theorem sub_lcAt (Wl l p : ℕ) (hl : l < 2 ^ Wl) :
    (carryOp subBit (lcAt Wl l p) (List.replicate Wl false ++ [true]).tail).2 = lcAt Wl l (p + 1) := by
  refine eq_lcAt (by simp [length_lcAt]) ?_
  rw [Nat.mod_eq_of_lt hl]
  exact countdown_dec (length_lcAt Wl l p) (by rw [lcAt_spec, Nat.mod_eq_of_lt hl])

/-- The zero test of the countdown, with the passed cut: past the cut at `p`. -/
theorem ge_lcAt (Wl l p : ℕ) (hl : l < 2 ^ Wl) :
    (decide (lcAt Wl l p = List.replicate Wl false) || decide (l < p)) = decide (l ≤ p) := by
  have e := eq_zeroW_iff (length_lcAt Wl l p) (W := Wl)
  by_cases hlp : l < p
  · simp [hlp, le_of_lt hlp]
  · simp only [hlp, decide_false, Bool.or_false]
    have hpl : p % 2 ^ Wl = p := Nat.mod_eq_of_lt (by omega)
    rw [decide_eq_decide, e, bitsVal_lcAt, hpl]
    constructor
    · intro h0
      by_contra hne
      have : l + (2 ^ Wl - p) = 2 ^ Wl + (l - p) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
      omega
    · intro hle
      have hp : p = l := by omega
      subst hp
      rw [show p + (2 ^ Wl - p) = 2 ^ Wl by omega, Nat.mod_self]

/-- The bit at position `p` of the word `W` cut at `l`. -/
theorem rd_take (W : List Bool) (l p : ℕ) :
    TableSpec.rd (W.take l) p = (hd ((W.drop p).take 1) && !decide (l ≤ p)) := by
  simp only [TableSpec.rd, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hp : p < l
  · simp only [hp, ite_true, show ¬ l ≤ p by omega, decide_false, Bool.not_false, Bool.and_true]
    rcases h : W[p]? with _ | b
    · rw [List.getElem?_eq_none_iff] at h
      rw [List.drop_eq_nil_of_le h]; rfl
    · obtain ⟨hpw, rfl⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.drop_eq_getElem_cons hpw]; rfl
  · simp [hp, show l ≤ p by omega]

/-- **One read.** -/
theorem rdS_atP (c : Cs) (W : List Bool) (l Wl : ℕ) (hl : l < 2 ^ Wl)
    (hzw : c.zw = List.replicate Wl false) (how : c.ow = (List.replicate Wl false ++ [true]).tail)
    (m : MS) (p : ℕ) : rdS c (atP W l Wl m p) = atP W l Wl m (p + 1) := by
  have hge : ge c (atP W l Wl m p) = decide (l ≤ p) := by
    simp only [ge, atP, hzw]; exact ge_lcAt Wl l p hl
  simp only [rdS, hge]
  simp only [atP, how, sub_lcAt Wl l p hl, lastBit, rd_take]
  congr 1
  · rw [List.tail_drop]
  · simp only [List.take_eq_nil_iff, List.drop_eq_nil_iff, Nat.one_ne_zero, false_or]
    by_cases h1 : min l W.length < p
    · simp [h1, show min l W.length < p + 1 by omega]
    · by_cases h2 : W.length ≤ p
      · simp [h2, show min l W.length < p + 1 by omega]
      · by_cases h3 : l ≤ p
        · simp [h3, show min l W.length < p + 1 by omega]
        · simp [h1, h2, h3, show ¬ min l W.length < p + 1 by omega]
