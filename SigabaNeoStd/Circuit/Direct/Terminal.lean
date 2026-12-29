import SigabaNeoStd.Circuit.Direct.Controller
import SigabaNeoStd.Circuit.Ops.Words

/-! Wrapping a direct block with a fixed-length return port costs only wiring. -/
namespace SigabaNeo.Circuit.Direct
open Ops Block
variable {ops : Nat}

theorem wordCode_bit (x : List Bool) (i : Nat) :
    (wordCode x).testBit i = if i = x.length then true else x.getD i false := by
  induction x generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [wordCode, Nat.testBit_succ, List.getD]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [wordCode, Nat.testBit_zero, Nat.add_mul_mod_self_left]
    | succ i =>
      have e : (b.toNat + 2*wordCode bs)/2 = wordCode bs := by cases b <;> simp; omega
      rw [wordCode,Nat.testBit_succ,e,ih,List.length_cons,List.getD_cons_succ]
      simp

def terminal (w : Nat) (b : Nat → Block) : Driver where
  width _ := w+2
  logic n := seq (b n) (wires fun i =>
    if i < 2 then .lit false else if i = w+2 then .lit true else .input (i-2))

theorem terminal_gates (w : Nat) (b : Nat → Block) (n : Nat) :
    ((terminal w b).controller (ops := ops)).gates n = (b n).work :=
  Driver.gates _ _

theorem terminal_emits (w : Nat) (b : Nat → Block) (h : List (List Bool)) (x : List Bool)
    (len : x.length = w)
    (correct : ∀ i < w, (b (encodeTuple h).length).run (fun j => (encodeTuple h).getD j false) i =
      x.getD i false) :
    (terminal w b).Emits h (.inl x : Event ops) := by
  constructor
  · subst w
    exact (output_width (ops := ops) x).2
  intro i hi
  change i < w + 2 + 1 at hi
  change _ = (2^2 * wordCode x).testBit i
  rw [Nat.testBit_two_pow_mul,wordCode_bit,len]
  by_cases h0 : i < 2
  · simp only [terminal,run,evaluate,h0,↓reduceIte,Pin.read,Function.comp_apply,
      decide_eq_false (show ¬ i ≥ 2 by omega),Bool.false_and]
  rw [decide_eq_true (by omega : i ≥ 2),Bool.true_and]
  by_cases h1 : i = w+2
  · simp [terminal,run,evaluate,Pin.read,h1]
  · simp only [terminal,run,evaluate,h0,h1,↓reduceIte,Pin.read,Function.comp_apply,
      show i-2 ≠ w by omega]
    exact correct _ (by omega)

theorem terminal_done (w : Nat) (b : Nat → Block) (h : List (List Bool)) (x : List Bool)
    (len : x.length = w)
    (correct : ∀ i < w, (b (encodeTuple h).length).run (fun j => (encodeTuple h).getD j false) i =
      x.getD i false) :
    ((terminal w b).controller (ops := ops)).Executes h (.pure x) :=
  Driver.done (terminal_emits w b h x len correct)

/-- Public truncation and zero extension of a single framed input. -/
def copyWord (w : Nat) := terminal w fun _ => wires fun i => .input (2*i+1)

def padWord (w : Nat) (x : List Bool) := x.take w ++ List.replicate (w - (x.take w).length) false

@[simp] theorem pad_length (w : Nat) (x : List Bool) : (padWord w x).length = w := by
  simp [padWord]

theorem copyWord_done (w : Nat) (x : List Bool) :
    ((copyWord w).controller (ops := ops)).Executes [x] (.pure (padWord w x)) := by
  apply terminal_done _ _ _ _ (pad_length w x)
  intro i hi
  change (encodeTuple [x]).getD (2*i+1) false = _
  rw [encodeTuple_cons,encodeTuple_nil,List.append_nil]
  by_cases h : i < x.length
  · simp [List.getD,frameBits_getElem_odd x i h,padWord,hi,h]
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp;omega)]
    simp [padWord,List.getD,List.getElem?_append_right (show (x.take w).length ≤ i by simp;omega),
      List.getElem?_replicate]
    split <;> rfl

end SigabaNeo.Circuit.Direct
