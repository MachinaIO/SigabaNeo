import SigabaNeoStd.Circuit.Unsigned.Lookup
import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Values
import SigabaNeoStd.Circuit.Unsigned.Share

namespace SigabaNeo.Lattices.GPU.Automorphism
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {C : Context}

/-! The CUDA layout uses bit-reversed NTT slots. Supply that permutation
as the static leaf order of the shared address selection tree. -/

private theorem reverse_mod (d x a : ℕ) : reverse d (x % 2^d) a = reverse d x a := by
  induction d generalizing x a with
  | zero => rfl
  | succ d ih =>
    rw [reverse,reverse,pow_succ',Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,ih]

def gather {m : ℕ} (v : Word C m) (d a : ℕ) (y : U64 C) :=
  Word.muxTree d y (fun i => v.atWord (reverse d i a))

theorem gather_value {m : ℕ} (v : Word C m) (d a : ℕ) (y : U64 C) (r : C.Input) :
    (gather v d a y).value r = Unsigned.wordAt (v.bits r) (reverse d (y.value r).toNat a) := by
  unfold gather Word.value
  rw [Word.bits_muxTree,reverse_mod]
  exact Word.value_atWord v _ r

def exponentNet (p : Param) (i : ℕ) (k : U64 C) : U64 C :=
  ((Word.lit (p.odd i)).mul k).bitAnd (.lit (UInt64.ofNat (2^(p.depth+1)-1)))

theorem exponent_value (p : Param) (i : ℕ) (k : U64 C) (r : C.Input) :
    (exponentNet p i k).value r = p.exponent (k.value r) i := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) p.depth_lt
  rw [exponentNet,Word.value_bitAnd,Word.value_mul,Word.value_lit,Word.value_lit,
    ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod,Param.exponent,UInt64.toNat_mod,p.modulus_eq,
    pow_succ,Nat.mul_comm _ 2,Param.degree]

def selectSlot (p : Param) (k v : Wires C) (i : ℕ) : U64 C :=
  let y := (exponentNet p i (k 0)).shr 1
  let row := Word.collect (fun j => v (p.offset i+j)) p.degree
  y.share row fun key data => gather data p.depth 0 key

theorem selectSlot_value (p : Param) (k v : Wires C) (r : C.Input) (i : ℕ) :
    (selectSlot p k v i).value r = p.output (fun j => (k j).value r) (fun j => (v j).value r) i := by
  let y := (exponentNet p i (k 0)).shr 1
  let row := Word.collect (fun j => v (p.offset i+j)) p.degree
  have key : (y.value r).toNat = (p.exponent ((k 0).value r) i).toNat/2 := by
    have h := (p.exponent ((k 0).value r) i).toNat_lt
    unfold y
    rw [Word.value_shr,exponent_value,Nat.shiftRight_eq_div_pow,
      UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  change (gather (Word.second C 64 (64*p.degree)) p.depth 0
    (Word.first C 64 (64*p.degree))).value ((y.bits r,row.bits r),r) = _
  refine (gather_value (Word.second C 64 (64*p.degree)) p.depth 0
    (Word.first C 64 (64*p.degree)) ((y.bits r,row.bits r),r)).trans ?_
  change Unsigned.wordAt (row.bits r) (reverse p.depth (y.value r).toNat 0) = _
  rw [key]
  exact Word.wordAt_collect (fun j => v (p.offset i+j)) r _
    (p.sourceSlot_lt ((k 0).value r) i)

end SigabaNeo.Lattices.GPU.Automorphism
