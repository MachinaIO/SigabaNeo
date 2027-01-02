import SigabaNeoStd.Lattices.GPU.Runtime.IntegerArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

theorem ownOut (h : Valid v) (hi : i < v.work) (hj : j ≤ v.words) :
    ∀ l, bytes 6 (8*(v.out i+j)) 8 l → v.own i l :=
  fun _ hit => .inl ⟨_,h.idx hi hj,Coord.packedDiv i (Nat.lt_succ_of_le hj),hit⟩

theorem ownBuf (v : Input) (i : ℕ) (hk : k < v.s.limbs) :
    ∀ l, bytes 3 (8*Storage.slot (v.buf i) 1 k) 8 l → v.own i l :=
  fun _ hit => .inr ⟨_,⟨k,hk,rfl⟩,hit⟩

theorem fitsBuf (hi : i < v.work) (hk : k < v.s.limbs) :
    8*Storage.slot (v.buf i) 1 k+8 ≤ v.call.scratch := by
  change 8*(i*v.s.limbs+k*1)+8 ≤ 8*(v.work*v.s.limbs)
  have := Coord.pack hi hk
  omega

def sign (v : Input) (i : ℕ) (M : Mem) := Word.At M 6 (8*v.out i) 8 0
def word (v : Input) (i j : ℕ) := v.out i+(j+1)
def contains (v : Input) (M : Mem) (i j x : ℕ) := Word.At M 6 (8*word v i j) 8 x
def words (v : Input) (M : Mem) (i x : ℕ) :=
  sign v i M ∧ ∀ j < v.words, contains v M i j (Digits.digit B x j)

def replace (v : Input) (M : Mem) (i j x : ℕ) := Word.put M 6 (8*word v i j) 8 x

theorem keptSign (old : sign v i M) (j x : ℕ) : sign v i (replace v M i j x) :=
  Storage.preserve old _ (by unfold word;omega) x

theorem keptWord (old : contains v M i k x) (ne : k ≠ j) (y : ℕ) :
    contains v (replace v M i j y) i k x :=
  Storage.preserve old _ (by unfold word;omega) y

theorem setWord (v : Input) (M : Mem) (i j : ℕ) (hx : x < B) :
    contains v (replace v M i j x) i j x := by
  have e := Word.stored M 6 (8*word v i j) 8 x
  rw [Nat.mod_eq_of_lt hx] at e;exact e

theorem outputs (v : Input) (i : ℕ) (out : words v M i (v.magnitude i)) :
    Storage.Outputs v.call v.owner v.value i M := by
  intro k _ hk
  have eq : v.out i+v.field k = k := by
    rw [← hk,Input.out,Input.owner,Input.field,mul_comm,Nat.div_add_mod]
  have b : v.field k < v.words+1 := Nat.mod_lt _ (Nat.succ_pos _)
  change Word.At M 6 (8*k) 8 (v.value k%B)
  rw [Input.value,hk]
  cases e : v.field k with
  | zero =>
    rw [e,add_zero] at eq
    rw [← eq];exact out.1
  | succ j =>
    rw [e] at eq b
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      Nat.mod_eq_of_lt (show Digits.digit B _ _ < B from Nat.mod_lt _ (by decide)),← eq]
    exact out.2 _ (Nat.lt_of_succ_lt_succ b)

theorem out_eq (h : Valid v) (hi : i < v.work) :
    low i (plus v.words 1) = v.out i := by
  have lim := (h.idx hi (Nat.zero_le _)).trans h.bound
  rw [inc h.small.1,low_eq]
  exact Nat.mod_eq_of_lt (by change v.out i < B;omega)

theorem slot_eq (h : Valid v) (hi : i < v.work) (hj : j ≤ v.words) :
    plus j (v.out i) = v.out i+j := by
  rw [plus_eq,add_comm]
  exact Nat.mod_eq_of_lt ((h.idx hi hj).trans (h.bound.trans (by decide)))


end SigabaNeo.Lattices.GPU.Runtime.Integers
