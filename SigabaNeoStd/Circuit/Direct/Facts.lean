import SigabaNeoStd.Circuit.Direct.Unframe
import SigabaNeoStd.Circuit.Direct.Correct

/-! Finite word interpretation and the shared comparator laws. -/
namespace SigabaNeo.Circuit.Direct
open Block
set_option autoImplicit false

theorem bits_eq {w : Nat} {x y : Bus} (h : ∀ i < w, x i = y i) : bits w x = bits w y := by
  have e : (List.range w).map x = (List.range w).map y :=
    List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))
  have d := congrArg (List.foldr (fun (b : Bool) a => b.toNat+2*a) 0) e
  simpa only [List.foldr_map,bits] using d

theorem bits_nat {w a : Nat} {x : Bus} (ha : a < 2^w) (h : ∀ i < w, x i = a.testBit i) :
    bits w x = a := by rw [bits_eq h,bits_testBit,Nat.mod_eq_of_lt ha]

theorem bits_word (w : Nat) (x : Bus) :
    bits w x = (BitVec.ofBoolListLE ((List.range w).map x)).toNat := by
  apply bits_nat (by simpa using (BitVec.ofBoolListLE ((List.range w).map x)).isLt)
  intro i hi
  change _ = (BitVec.ofBoolListLE _).getLsbD i
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,hi]

theorem bits_lt (w : Nat) (x : Bus) : bits w x < 2^w := by
  rw [bits_word]
  simpa using (BitVec.ofBoolListLE ((List.range w).map x)).isLt

theorem bits_at {w i : Nat} (x : Bus) (hi : i < w) : (bits w x).testBit i = x i := by
  rw [bits_word]
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,hi]

theorem values_at {w i : Nat} (xs : List Nat) (j : Nat) (hi : i < w) :
    values w xs (j*w+i) = (xs.getD j 0).testBit i := by
  simp [values,Nat.mul_comm j w,Nat.mul_add_div (show 0<w by omega),Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi]

theorem append_read (x : Bus) (n : Nat) (r s : Route) :
    Pin.read x ∘ append n r s = append n (Pin.read x ∘ r) (Pin.read x ∘ s) := by
  funext i
  simp only [Function.comp_apply,append]
  split <;> rfl

theorem pin_read (x : Bus) (j : Nat) : Pin.read x ∘ pins j = fun i => x (j+i) := rfl

theorem literal_read (x : Bus) (j : Nat) : Pin.read x ∘ literal j = j.testBit := rfl

namespace Block

theorem xor_bit (a b : Block) (x : Bus) :
    (xor a b).run x 0 = (a.run x 0 ^^ b.run x 0) := by
  simp only [xor,gate,bind,wire,pins,run,evaluate,Pin.read,append,Function.comp_apply]
  cases (a.evaluate x).read 0 <;> cases (b.evaluate x).read 0 <;> rfl

theorem all_iff (x : Bus) (n : Nat) :
    (all n).run x 0 = true ↔ ∀ j < n, x j = true := by
  induction n with
  | zero => simp [all,reduce,run,evaluate,constant,literal,Pin.read]
  | succ n ih =>
    let z := append 1 ((all n).run x) (Pin.read x ∘ pins n)
    have h : (all (n+1)).run x 0 = (band (wire 0) (wire 1)).run z 0 := by
      simp only [all,reduce,run,evaluate,List.range_succ,List.foldl_append,List.foldl_cons,
        List.foldl_nil,z]
    rw [h,band_bit,wire_id,wire_at]
    change (((all n).run x 0 && x n) = true) ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun ⟨a,b⟩ j hj => if e : j=n then e.symm ▸ b else a j (by omega),
      fun z => ⟨fun j hj => z j (by omega), z n (by omega)⟩⟩

theorem any_iff (x : Bus) (n : Nat) :
    (any n).run x 0 = true ↔ ∃ j < n, x j = true := by
  induction n with
  | zero => simp [any,reduce,run,evaluate,constant,literal,Pin.read]
  | succ n ih =>
    let z := append 1 ((any n).run x) (Pin.read x ∘ pins n)
    have h : (any (n+1)).run x 0 = (bor (wire 0) (wire 1)).run z 0 := by
      simp only [any,reduce,run,evaluate,List.range_succ,List.foldl_append,List.foldl_cons,
        List.foldl_nil,z]
    rw [h,bor_bit,wire_id,wire_at]
    change (((any n).run x 0 || x n) = true) ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j=n
      · exact .inr (he ▸ h)
      · exact .inl ⟨j,by omega,h⟩

theorem any_bit {n a : Nat} (x : Bus) (ha : a < 2^n)
    (h : ∀ i < n, x i = a.testBit i) : (any n).run x 0 = decide (a ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [any_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,e⟩ rfl
    simp [h j hj] at e
  · intro e
    by_contra! hh
    apply e
    have hv := bits_nat ha h
    rw [← hv]
    exact bits_nat (Nat.two_pow_pos n) (by intro j hj; simp [hh j hj])

theorem eq_iff (x : Bus) (n : Nat) :
    (Block.eq n).run x 0 = true ↔ ∀ j < n, x j = x (n+j) := by
  rw [Block.eq,seq_run,all_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [batch_one _ _ _ hj,inv_bit,xor_bit,wire_id,wire_at]
  change (!(x j ^^ x (n+j))) = true ↔ _
  cases x j <;> cases x (n+j) <;> decide

theorem eq_bit {w a b : Nat} (x : Bus) (ha : a < 2^w) (hb : b < 2^w)
    (xa : ∀ i < w, x i = a.testBit i) (xb : ∀ i < w, x (w+i) = b.testBit i) :
    (Block.eq w).run x 0 = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [eq_iff,decide_eq_true_eq]
  constructor
  · intro e
    exact (bits_nat ha xa).symm.trans (bits_nat hb (fun i hi => (e i hi).trans (xb i hi)))
  · rintro rfl j hj
    rw [xa _ hj,xb _ hj]

theorem before_bit {w a : Nat} (x : Bus) (ha : a < 2^w)
    (h : ∀ i < w, x i = a.testBit i) (j : Nat) :
    (before w j).run x 0 = decide (j < a) := by
  rw [before]
  split
  · rw [constant_run,decide_eq_false (by omega)];rfl
  · rw [binary_run]
    apply lt_bit _ (by omega : j < 2^w) ha
    · intro i hi; rw [append_left hi,constant_run]
    · intro i hi; rw [append_right,wire_id,h _ hi]

theorem isValue_bit {w a : Nat} (x : Bus) (ha : a < 2^w)
    (h : ∀ i < w, x i = a.testBit i) (j : Nat) :
    (isValue w j).run x 0 = decide (j = a) := by
  rw [isValue]
  split
  · rw [constant_run,decide_eq_false (by omega)];rfl
  · rw [binary_run]
    apply eq_bit _ (by omega : j < 2^w) ha
    · intro i hi; rw [append_left hi,constant_run]
    · intro i hi; rw [append_right,wire_id,h _ hi]

end Block
end SigabaNeo.Circuit.Direct

namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false

theorem limit_at {w l : Nat} (x : Bus) (a : l < 2^w)
    (h : ∀ i < w, x i = l.testBit i) (n i : Nat) (hi : i < w) :
    (limit w n).run x i = (min l n).testBit i := by
  rw [limit]
  split
  · rw [wire_id,h i hi,min_eq_left (by omega)]
  rw [seq_run,mux_bit _ _ hi,pair_run,pair_run,append_left (by decide : 0<1),
    before_bit _ a h,Nat.add_assoc,append_right,append_right,append_left hi,append_right,
    wire_id,constant_run,h _ hi]
  by_cases e : n < l
  · rw [decide_eq_true e,ite_eq_left rfl,min_eq_right (by omega)]
  · rw [decide_eq_false e,ite_eq_right (by decide),min_eq_left (by omega)]

end SigabaNeo.Circuit.Direct.Compiler
