import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Streams
import SigabaNeoStd.Circuit.Unsigned.Fields
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! Wires follow the nine allocated slots. Offsets, transfer widths and
allocation sizes are public. The initial memory can be arbitrary. -/

variable {C : Context} {w n : ℕ}

abbrev Ram (C : Context) := ℕ → ℕ → Word C 8

namespace Ram

def read (x : Ram C) (r : C.Input) : Bank :=
  fun k j ↦ ⟨((x k j).bits r).toNat,((x k j).bits r).isLt⟩

def initial (b : Bank) : Ram C := fun k j ↦ .constant 8 (b k j).val

@[simp] theorem read_initial (b : Bank) (r : C.Input) : read (initial b) r = b := by
  funext k j
  apply Fin.ext
  exact (congrArg BitVec.toNat (Word.bits_constant _ _ _)).trans
    ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (b k j).isLt))

def raw (x : Ram C) (k b w : ℕ) :=
  Word.collectBlocks (fun i ↦ x k (b+i)) w

theorem raw_eq (x : Ram C) (k b w : ℕ) (r : C.Input) :
    ((raw x k b w).bits r).toNat = (read x r).word k b w := by
  apply Bank.ext_bits ((raw x k b w).bits r).isLt (Bank.word_lt ..)
  intro i hi
  rw [raw,Lachesis.bits,← blockAt_toNat,Word.blockAt_collect _ _ _ hi,Lachesis.bits,Bank.word,
    pack_get,List.getD,List.getElem?_map,List.getElem?_range hi,Option.map_some,
    Option.getD_some,Nat.mod_eq_of_lt (show (read x r k (b+i)).val < 2^8 from
      (read x r k (b+i)).isLt)]
  rfl

theorem raw_zero (x : Ram C) (k w : ℕ) (r : C.Input) :
    (raw x k 0 w).bits r = (read x r).raw k w := by
  apply BitVec.eq_of_toNat_eq
  rw [raw_eq,Bank.raw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Bank.word_lt ..)]

def word (x : Ram C) (k b w : ℕ) := ofWord (raw x k b w)

def array (x : Ram C) (k b w i : ℕ) := word x k (b+w*i) w

@[simp] theorem read_word (x : Ram C) (k b w : ℕ) (r : C.Input) :
    (word x k b w).read r = (read x r).word k b w := raw_eq ..

@[simp] theorem read_array (x : Ram C) (k b w i : ℕ) (r : C.Input) :
    (array x k b w i).read r = (read x r).array k b w i := raw_eq ..

def byte (z : Word C n) (j : ℕ) := z.slice (8*j) 8

@[simp] theorem byte_eq (z : Word C n) (j : ℕ) (r : C.Input) :
    ((byte z j).bits r).toNat = (Driver.bytes (z.bits r) j).val := by
  rw [byte,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]; rfl

def fill (x : Ram C) (k b n : ℕ) (a : Fin 256) : Ram C :=
  fun i j ↦ if i = k ∧ b ≤ j ∧ j < b+n then .constant 8 a.val else x i j

@[simp] theorem read_fill (x : Ram C) (k b n : ℕ) (a : Fin 256) (r : C.Input) :
    read (fill x k b n a) r = (read x r).fill k b n a := by
  funext i j
  by_cases h : i = k ∧ b ≤ j ∧ j < b+n
  · apply Fin.ext
    simp only [read,fill,Bank.fill,ite_eq_left h,Word.bits_constant,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt a.isLt
  · simp only [read,fill,Bank.fill,ite_eq_right h]

def load (x : Ram C) (z : Word C n) (start count : ℕ) : Ram C :=
  fun i j ↦ if i = 4 ∧ j < 8*count then byte z (8*start+j) else x i j

@[simp] theorem read_load (x : Ram C) (z : Word C n) (start count : ℕ) (r : C.Input) :
    read (load x z start count) r =
      (read x r).load (Driver.bytes (z.bits r)) start count := by
  funext i j
  by_cases h : i = 4 ∧ j < 8*count
  · apply Fin.ext
    simp only [read,load,Bank.load,ite_eq_left h,byte_eq]
  · simp only [read,load,Bank.load,ite_eq_right h]

def input (b : Bank) (x : Word C w) (y : Word C n) : Ram C :=
  fun k j ↦ if k = 7 then byte x j else if k = 8 then byte y j else initial b k j

theorem input_eq {s : Shape} (b : Bank) (x : Word C (8*s.keyBytes))
    (y : Word C (8*s.targetBytes)) (r : C.Input) :
    read (input b x y) r = Driver.input (s:=s) b (x.bits r) (y.bits r) := by
  funext k j
  by_cases h : k = 7
  · apply Fin.ext
    simp only [read,input,Driver.input,ite_eq_left h,byte_eq]
  by_cases l : k = 8
  · apply Fin.ext
    simp only [read,input,Driver.input,ite_eq_right h,ite_eq_left l,byte_eq]
  · simp only [read,input,Driver.input,ite_eq_right h,ite_eq_right l]
    exact congrFun (congrFun (read_initial b r) k) j

end Ram

namespace Store
variable (u : Buffers)

/-- Slot j occupies an interval beginning at its public bit offset. -/
def offset : ℕ → ℕ
  | 0 => 0
  | k+1 => 8*u.size k + offset k

abbrev Frame (C : Context) := Word C (offset u 9)

def bundle (x : Ram C) : (k : ℕ) → Word C (offset u k)
  | 0 => .constant 0 0
  | k+1 => (Ram.raw x k 0 (u.size k)).cat (bundle x k)

def freeze (x : Ram C) : Frame u C := bundle u x 9

def view (z : BitVec (offset u 9)) : Bank := fun k j ↦
  if k < 9 ∧ j < u.size k then
    ⟨(z.extractLsb' (offset u k + 8*j) 8).toNat,(z.extractLsb' (offset u k + 8*j) 8).isLt⟩
  else 0

def wires (z : Frame u C) : Ram C := fun k j ↦
  if k < 9 ∧ j < u.size k then z.slice (offset u k + 8*j) 8 else .constant 8 0

@[simp] theorem read_wires (z : Frame u C) (r : C.Input) :
    Ram.read (wires u z) r = view u (z.bits r) := by
  funext k j
  apply Fin.ext
  by_cases h : k < 9 ∧ j < u.size k
  · simp only [Ram.read,wires,view,ite_eq_left h,Word.bits_slice]
  · simp only [Ram.read,wires,view,ite_eq_right h,Word.bits_constant]; rfl

private theorem interval (k n : ℕ) (h : k ≤ n) : offset u k ≤ offset u n := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [offset]; omega

private theorem bundle_byte (x : Ram C) (r : C.Input) (k j : ℕ) (hj : j < u.size k)
    (n : ℕ) (hk : k < n) :
    ((bundle u x n).bits r).extractLsb' (offset u k + 8*j) 8 = (x k j).bits r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bundle]
    erw [Word.bits_cat]
    change (((Ram.raw x n 0 (u.size n)).bits r ++ (bundle u x n).bits r).extractLsb'
      (offset u k+8*j) 8) = _
    by_cases eq : k = n
    · subst n
      have e := Word.blockAt_collect (fun i ↦ x k (0+i)) r j hj
      rw [Nat.zero_add] at e
      rw [← e, Ram.raw]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat,blockAt_toNat,BitVec.toNat_append_eq_mul_add,
        Nat.shiftRight_eq_div_pow,pow_add,← Nat.div_div_eq_div_mul,Nat.add_comm,
        Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt ((bundle u x k).bits r).isLt,
        Nat.zero_add]
    · have h := interval u (k+1) n (by omega)
      rw [offset] at h
      rw [← ih (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
        ite_eq_left (show offset u k+8*j+i < offset u n by omega)]

theorem view_freeze (x : Ram C) (r : C.Input) (k j : ℕ) :
    view u ((freeze u x).bits r) k j =
      if k < 9 ∧ j < u.size k then Ram.read x r k j else 0 := by
  unfold view
  split
  · rename_i h
    apply Fin.ext
    exact congrArg BitVec.toNat (bundle_byte u x r k j h.2 9 h.1)
  · rfl

end Store

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
