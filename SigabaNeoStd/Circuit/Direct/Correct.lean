import SigabaNeoStd.Circuit.Direct.Library
import SigabaNeoStd.Circuit.Ops

/-! Pointwise correctness of direct kernels, including input and output ports. -/
namespace SigabaNeo.Circuit.Direct
open Block
set_option autoImplicit false

theorem bits_testBit (w x : Nat) : bits w x.testBit = x % 2^w := by
  induction w generalizing x with
  | zero => simp [bits, Nat.mod_one]
  | succ w ih =>
    have t : (x.testBit 0).toNat = x % 2 := by
      simp [Nat.testBit_eq_decide_div_mod_eq, Bool.toNat]
      split <;> omega
    unfold bits
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, t]
    change _ + 2 * (List.range w).foldr (fun i a => (x.testBit (i+1)).toNat + 2*a) 0 = _
    simp only [← Nat.testBit_div_two]
    rw [← bits, ih, Nat.pow_succ', Nat.mod_mul]

/-- Correctness includes the association between the label and the physical circuit. -/
def Certified (d : Component) (ps : List Nat) : Prop :=
  ∃ k, library d.name ps = some k ∧ k.Correct d ps

theorem certified_const (w x : Nat) : Certified Ops.Const [w,x] := by
  refine ⟨⟨constant x,none⟩, rfl, ?_⟩
  intro xs cs hx hc
  change some [[bits w (fun i => x.testBit (0+0*w+i))]] = some [[x % 2^w]]
  simp [bits_testBit]

private theorem bitPair (xs : List (List Nat))
    (h : Ops.And.Shaped [] Ops.And.inputs xs) :
    ∃ a b : Nat, xs = [[a],[b]] ∧ a < 2 ∧ b < 2 := by
  rcases h with ⟨len,h⟩
  change xs.length = 2 at len
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp len
  have hu := h (Ops.pt "a" 1 1,u) (by exact List.mem_cons_self)
  have hv := h (Ops.pt "b" 1 1,v) (by exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 from hu.1)
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from hv.1)
  exact ⟨a,b,rfl,hu.2 a List.mem_cons_self,hv.2 b List.mem_cons_self⟩

theorem certified_and : Certified Ops.And [] := by
  refine ⟨⟨band (wire 0) (wire 1),none⟩, rfl, ?_⟩
  intro xs cs hx hc
  obtain ⟨a,b,rfl,ha,hb⟩ := bitPair xs hx
  interval_cases a <;> interval_cases b <;> rfl

theorem certified_or : Certified Ops.Or [] := by
  refine ⟨⟨bor (wire 0) (wire 1),none⟩, rfl, ?_⟩
  intro xs cs hx hc
  obtain ⟨a,b,rfl,ha,hb⟩ := bitPair xs hx
  interval_cases a <;> interval_cases b <;> rfl

theorem certified_andNot : Certified Ops.AndNot [] := by
  refine ⟨⟨band (wire 0) (inv (wire 1)),none⟩, rfl, ?_⟩
  intro xs cs hx hc
  obtain ⟨a,b,rfl,ha,hb⟩ := bitPair xs hx
  interval_cases a <;> interval_cases b <;> rfl

theorem certified_inc (w : Nat) : Certified Ops.Inc [w] := by
  refine ⟨⟨binary w (add w) (wire 0) (constant 1),none⟩, rfl, ?_⟩
  intro xs cs hx hc
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
  have hu := hx.2 (Ops.pt "a" 1 "W",u) List.mem_cons_self
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 from hu.1)
  have ha : a < 2^w := hu.2 a List.mem_cons_self
  let x := inputs (Ops.Inc.env [w]) Ops.Inc.inputs [[a]] cs
  let y := append w (fun j => x (0+j)) (Nat.testBit 1)
  change some [[bits w (fun i => (add w).run y (0+0*w+i))]] = some [[(a+1)%2^w]]
  have e : (add w).run y = ((BitVec.ofNat w a).toNat + (BitVec.ofNat w 1).toNat).testBit := by
    apply add_exact
    · intro i
      simp only [y, Nat.zero_add]
      change append w (append (1*w) (values w [a]) (fun j => cs.getD j false))
        (Nat.testBit 1) i = _
      simp [append,i.isLt,values,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt,
        BitVec.getLsbD,Nat.mod_eq_of_lt ha]
    · intro i
      simp [y,append,BitVec.getLsbD,Nat.testBit_mod_two_pow,i.isLt]
  simp only [e,Nat.zero_mul,Nat.zero_add,bits_testBit,BitVec.toNat_ofNat,Nat.mod_add_mod,
    Nat.add_mod_mod]
end SigabaNeo.Circuit.Direct
