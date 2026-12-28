import PE.Universe
import PE.Utils.BranchingProgram.Layered

/-! Symbol widths, the bits of a symbol (most significant first) and the encoding of one-bit
messages. The indexed attributes, programs and universe of the problem are defined in
`PE.GrowingBranchingProgram`. -/

namespace AdvancedCryptography.PE.BranchingProgram

open SigabaNeo

/-! ### The symbol width -/

/-- A symbol width: `bits` bits per symbol, dividing `128`. -/
structure Width where
  /-- The bits of a symbol. -/
  bits : ℕ
  dvd : bits ∣ 128
  pos : 0 < bits

namespace Width

/-- The number of symbols: `128 / bits`. -/
def len (w : Width) : ℕ := 128 / w.bits

theorem len_pos (w : Width) : 0 < w.len :=
  Nat.div_pos (Nat.le_of_dvd (by norm_num) w.dvd) w.pos

theorem bits_mul_len (w : Width) : w.bits * w.len = 128 := Nat.mul_div_cancel' w.dvd

end Width

/-- The width of 8 bits: 16 symbols of 8 bits. -/
def w8 : Width := ⟨8, by norm_num, by norm_num⟩

/-! ### Symbols -/

/-- A symbol of width `w`. -/
abbrev Symbol (w : Width) := Fin (2 ^ w.bits)

/-- The bits of a symbol, most significant first. -/
def symbolBits (w : Width) (a : Symbol w) : List Bool :=
  List.ofFn fun i : Fin w.bits => a.val.testBit (w.bits - 1 - i.val)

theorem length_symbolBits (w : Width) (a : Symbol w) : (symbolBits w a).length = w.bits := by
  simp [symbolBits]

theorem symbolBits_injective (w : Width) : Function.Injective (symbolBits w) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w.bits
  · have hf := congrFun (List.ofFn_injective h) ⟨w.bits - 1 - j, by omega⟩
    have e : w.bits - 1 - (w.bits - 1 - j) = j := by omega
    simpa only [e] using hf
  · have hK : w.bits ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hK)),
      Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hK))]

theorem flatMap_symbolBits_injective (w : Width) :
    ∀ {l l' : List (Symbol w)}, l.flatMap (symbolBits w) = l'.flatMap (symbolBits w) → l = l'
  | [], [], _ => rfl
  | [], s :: l', h => by
    have := congrArg List.length h
    simp [length_symbolBits] at this
    have := w.pos; omega
  | s :: l, [], h => by
    have := congrArg List.length h
    simp [length_symbolBits] at this
    have := w.pos; omega
  | s :: l, s' :: l', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_symbolBits, length_symbolBits])
    rw [symbolBits_injective w h1, flatMap_symbolBits_injective w h2]

/-! ### The message -/

/-- A message, one bit, encoded as itself. -/
def encMsg : Bool ↪ List Bool := ⟨fun b => [b], fun _ _ h => List.singleton_inj.mp h⟩

end AdvancedCryptography.PE.BranchingProgram
