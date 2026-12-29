import SigabaNeoStd.Circuit.Direct.Residue
import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! The six scalar kernels implement both their guards and their values. -/
namespace SigabaNeo.Circuit.Direct.Residue
open Block Compiler
set_option autoImplicit false
set_option maxHeartbeats 700000

def extract (w off : Nat) (y : Bus) := bits w (fun i => y (off+0*w+i))

theorem extract_eq {y : Bus} {w off a : Nat} (h : Holds y off w a) (ha : a < 2^w) :
    extract w off y = a := by
  apply bits_nat ha
  simpa [Holds] using h

theorem add : HasKernel Word.AddMod 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨addMod w,some (residuesValid w 2)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,q,rfl,ha,hb,hq⟩ :=
    inputs3 (d := Word.AddMod) rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input3 w a b q
  have hx := triple w a b q
  change (if (residuesValid w 2).run x 0 then
      some [[extract w 0 ((addMod w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && true))) then
      some [[(a+b)%q]] else none
  dsimp only [x]
  rw [valid3 hx ha hb hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.add ok.2.1 ok.2.2.1 hq
    rw [extract_eq out (bound _)]
  · rfl

theorem sub : HasKernel Word.SubMod 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨subMod w,some (residuesValid w 2)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,q,rfl,ha,hb,hq⟩ :=
    inputs3 (d := Word.SubMod) rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input3 w a b q
  have hx := triple w a b q
  change (if (residuesValid w 2).run x 0 then
      some [[extract w 0 ((subMod w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && true))) then
      some [[(a+q-b)%q]] else none
  dsimp only [x]
  rw [valid3 hx ha hb hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.sub ok.2.1 ok.2.2.1 hq
    rw [extract_eq out (bound _)]
  · rfl

theorem mul : HasKernel Word.MulMod 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨mulMod w,some (residuesValid w 2)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,q,rfl,ha,hb,hq⟩ :=
    inputs3 (d := Word.MulMod) rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input3 w a b q
  have hx := triple w a b q
  change (if (residuesValid w 2).run x 0 then
      some [[extract w 0 ((mulMod w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && true))) then
      some [[a*b%q]] else none
  dsimp only [x]
  rw [valid3 hx ha hb hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.mul ok.2.1 ok.2.2.1 hq
    rw [extract_eq out (bound _)]
  · rfl

theorem mulAdd : HasKernel Word.MulAddMod 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨mulAddMod w,some (residuesValid w 3)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,t,q,rfl,ha,hb,ht,hq⟩ :=
    inputs4 (d := Word.MulAddMod) (u := "c") (v := "a") (t := "b") rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input4 w a b t q
  have hx := quad w a b t q
  change (if (residuesValid w 3).run x 0 then
      some [[extract w 0 ((mulAddMod w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && (decide (t<q) && true)))) then
      some [[(a+b*t)%q]] else none
  dsimp only [x]
  rw [valid4 hx ha hb ht hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.mulAdd ok.2.1 ok.2.2.1 ok.2.2.2.1 hq
    rw [extract_eq out (bound _)]
  · rfl

theorem gs : HasKernel Word.ButterflyGS 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨butterflyGS w,some (residuesValid w 3)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,t,q,rfl,ha,hb,ht,hq⟩ :=
    inputs4 (d := Word.ButterflyGS) (u := "a") (v := "b") (t := "t") rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input4 w a b t q
  have hx := quad w a b t q
  change (if (residuesValid w 3).run x 0 then
      some [[extract w 0 ((butterflyGS w).run x)],[extract w (0+1*w) ((butterflyGS w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && (decide (t<q) && true)))) then
      some [[(a+b)%q],[(a+q-b)*t%q]] else none
  dsimp only [x]
  rw [valid4 hx ha hb ht hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.gs ok.2.1 ok.2.2.1 ok.2.2.2.1 hq
    rw [Nat.one_mul,Nat.zero_add,extract_eq out.1 (bound _),extract_eq out.2 (bound _)]
  · rfl

theorem ct : HasKernel Word.ButterflyCT 1 := by
  intro args hl
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨butterflyCT w,some (residuesValid w 3)⟩,rfl,?_⟩
  intro xs cs h hc
  obtain ⟨a,b,t,q,rfl,ha,hb,ht,hq⟩ :=
    inputs4 (d := Word.ButterflyCT) (u := "a") (v := "b") (t := "t") rfl rfl h
  have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
  subst cs
  let x := input4 w a b t q
  have hx := quad w a b t q
  change (if (residuesValid w 3).run x 0 then
      some [[extract w 0 ((butterflyCT w).run x)],[extract w (0+1*w) ((butterflyCT w).run x)]] else none) =
    if (decide (0<q) && (decide (a<q) && (decide (b<q) && (decide (t<q) && true)))) then
      some [[(a+b*t)%q],[(a+q-b*t%q)%q]] else none
  dsimp only [x]
  rw [valid4 hx ha hb ht hq]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound (m : Nat) := Nat.lt_trans (Nat.mod_lt m ok.1) hq
    have out := hx.ct ok.2.1 ok.2.2.1 ok.2.2.2.1 hq
    rw [Nat.one_mul,Nat.zero_add,extract_eq out.1 (bound _),extract_eq out.2 (bound _)]
  · rfl

end SigabaNeo.Circuit.Direct.Residue
