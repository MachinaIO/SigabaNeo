import PE.BranchingProgram
import PE.GrowingBranchingEncoding

/-! Read-once branching programs with one fresh byte at each security-indexed layer: the
attributes (`Attribute κ`, `κ` bytes, encoded most significant bit first), the programs
(`Program S κ`), their output, the universe of the problem (`univ κ`), the canonical table word
(`tableWord`) and the predicate class (`BranchingPrograms`) at the opaque positive width
(`width`). -/

namespace AdvancedCryptography.PE.BranchingProgram.Growing

abbrev Attribute (n : ℕ) := Fin n → Symbol w8

def encAttribute (n : ℕ) : Attribute n ↪ List Bool where
  toFun x := (List.ofFn x).flatMap (symbolBits w8)
  inj' _ _ h := List.ofFn_injective (flatMap_symbolBits_injective w8 h)

theorem attribute_length {n : ℕ} (x : Attribute n) : (encAttribute n x).length = 8*n := by
  change ((List.ofFn x).flatMap (symbolBits w8)).length = 8*n
  rw [List.length_flatMap]
  simp only [Function.comp_def, List.map_ofFn, length_symbolBits,
    List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Nat.mul_comm _ _

/-- At the empty index the output is constant. Every positive index has one output
layer preceded by exactly the transitions needed to read the other bytes. -/
def Program (states : ℕ) : ℕ → Type
  | 0 => Bool
  | t+1 => LayeredProgram (Symbol w8) states t

def output {S : ℕ} (positive : 0 < S) : (n : ℕ) → Program S n → Attribute n → Bool
  | 0, bit, _ => bit
  | t+1, F, x => F.output ⟨0, positive⟩ (fun i => x i.castSucc) (x (Fin.last t))

def univ (n : ℕ) : Universe where
  Attr := Attribute n
  Msg := Bool
  encAttr := encAttribute n
  encMsg := BranchingProgram.encMsg
  desc := []

open SigabaNeo SigabaNeo.DSL

/-- The canonical word of a program: its constant bit at index `0`, its tables above. -/
def tableWord {S : ℕ} (hS : 0 < S) : (n : ℕ) → Program S n → List Bool
  | 0, b => [b]
  | _ + 1, F => layerTableWord hS F

theorem tableWord_injective {S : ℕ} (hS : 0 < S) (n : ℕ) : Function.Injective (tableWord hS n) := by
  cases n with
  | zero => exact fun _ _ => List.singleton_inj.mp
  | succ t =>
    intro F G e
    have e' : layerTableWord hS F = layerTableWord hS G := e
    rw [← decodeLayerTable_encode hS F, ← decodeLayerTable_encode hS G, e']

/-- Branching programs with canonical table words. A program authorizes `x` when it returns false. -/
def BranchingPrograms (S : ℕ) (positive : 0 < S) (n : ℕ) : FunctionClass (Attribute n) Bool where
  Desc := Program S n
  hasBits := ⟨⟨tableWord positive n, tableWord_injective positive n⟩⟩
  eval F x := !output positive n F x

@[simp] theorem bits_branchingPrograms (S : ℕ) (positive : 0 < S) (n : ℕ)
    (F : (BranchingPrograms S positive n).Desc) : bits F = tableWord positive n F := rfl

/-! ### The width of the programs

The closed problem uses the same opaque positive width at every index. -/

/-- A positive width whose value is opaque to the submission proofs. -/
opaque positiveWidth : ℕ+

/-- The number of states of the programs, the same at every index. -/
abbrev width : ℕ := positiveWidth

theorem width_pos : 0 < width := positiveWidth.pos

end AdvancedCryptography.PE.BranchingProgram.Growing
