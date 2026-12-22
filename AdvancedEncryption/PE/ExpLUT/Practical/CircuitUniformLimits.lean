import PE.ExpLUT.Practical.CircuitUniformLength

/-! Bounds on the scheduler's prepared input. All dimensions are upper
bounds. No multiplicative factor for the number of iterations appears
in the code size. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

namespace Macro
variable {m n u v R : ℕ}

structure ProbeSize (p : Test m n) (u : ℕ) : Prop where
  steps : p.ops.length ≤ u
  ops : ∀ x ∈ p.ops, x.top ≤ width m n u
  refs : ∀ i, (p.bits i).addr ≤ width m n u

theorem probe_size {f : Flags m} (q : Network m n u f) : ProbeSize q.test u := by
  refine ⟨?_,?_,fun i => Nat.le_of_lt_succ ((q.2.2 i).src.decode _).addr.isLt⟩
  · simpa [Network.test,code] using q.2.1.bound
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact max_le (max_le (Nat.le_of_lt_succ i.a.addr.isLt)
      (Nat.le_of_lt_succ i.b.addr.isLt)) (Nat.le_of_lt_succ i.dst.isLt)

theorem loop_length {p : Test m n} (h : ProbeSize p u) : p.loop.length ≤ u+3*m := by
  have f (is : List (Fin m)) : (mix p.bits is).length = 3*is.length := by
    induction is with
    | nil => rfl
    | cons i l ih =>
      rw [mix,List.flatMap_cons,List.length_append,←mix,ih]
      simp [select]; omega
  rw [Test.loop,List.length_append,List.length_map,f,List.length_finRange]
  exact Nat.add_le_add_right h.steps _

theorem loop_bound {p : Test m n} (h : ProbeSize p u) :
    ∀ x ∈ p.loop, x.top ≤ base m+width m n u := by
  intro x hx
  rcases List.mem_append.mp hx with b|b
  · obtain ⟨i,e,rfl⟩ := List.mem_map.mp b
    have l := h.ops i e
    unfold Bin.top at l
    simp only [Bin.top,Bin.move]
    omega
  · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp b
    have l := h.refs i
    simp only [select,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl <;>
      simp only [Bin.top,whenTrue,whenFalse,Ref.move,base,width] at * <;> omega

def limit (s r : ℕ) := 100*s*fee (6*s)+100*s+100+r

theorem batch_limit {p : Test m n} {k : Kernel} {b w r : ℕ} {d : Fin m → Addr}
    (q : ProbeSize p u) (h : Small k (width m n w) w v)
    (g : ∀ i, norm (d i) ≤ m+b) :
    (encCall (book m b p k d,r)).length ≤ limit (m+b+n+u+w+v+1) r := by
  let a := shiftA m b
  let l := plus a (n+1)
  let z := plus l (base m)
  let S := m+b+n+u+w+v+1
  let T := 6*S
  have ea : norm a = m+b := norm_shift _ _
  have el : norm l = m+b+(n+1) := by rw [show l = plus a (n+1) from rfl,norm_plus,ea]
  have ez : norm z = m+b+(n+1)+(m+2) := by rw [show z = plus l (base m) from rfl,norm_plus,el]; rfl
  have pr := charge_pre (z := a) (R := T) (n := n) (by unfold T S; omega)
  have c := charge_copy (z := plus z m) (R := T) (d := fun i : Fin (n+1) => plus a i.val)
    (by rw [norm_plus]; unfold T S; omega) (by intro i; rw [norm_plus]; unfold T S; omega)
  have gd (i) : norm (d i) ≤ T := by specialize g i; unfold T S; omega
  have c1 := charge_copy (z := l) (by unfold T S; omega) gd
  have c2 := charge_copy (z := z) (by unfold T S; omega) gd
  have c3 := charge_copy (z := z) (R := T) (d := fun i : Fin m => plus l i.val)
    (by unfold T S; omega) (by intro i; rw [norm_plus]; unfold T S; omega)
  have t := (charge_ops (z := l) (R := T) (loop_bound q) (by unfold T S width base; omega)).trans
    (Nat.mul_le_mul_right _ (loop_length q))
  have f := charge_finish (z := z) (R := T) h (by unfold T S width; omega)
  change (encCall (((m,b,n),pre a n ++ copies (plus z m) (fun i : Fin (n+1) => plus a i.val)
    ++ copies l d, copies z d ++ p.loop.flatMap (atBase l),
    copies z (fun i : Fin m => plus l i.val) ++ finish z k),r)).length ≤ limit S r
  rw [encoding,charge_add,charge_add,charge_add,charge_add,limit]
  change _ ≤ 100*S*fee T+100*S+100+r
  simp only [Nat.add_mul,one_mul,←Nat.mul_assoc] at pr c c1 c2 c3 f t
  simp only [Nat.mul_comm _ 3,Nat.mul_assoc] at c c1 c2 c3 f t
  simp only [Nat.mul_assoc 100,show S=m+b+n+u+w+v+1 from rfl,Nat.add_mul,one_mul]
  omega

theorem single_limit {k : Kernel} (h : Small k (width m n u) u v) :
    (encCall (once m n k,0)).length ≤ limit (m+n+u+v+1) 0 := by
  let S := m+n+u+v+1
  let T := 6*S
  have pr := charge_pre (z := shiftA m 0) (R := T) (n := n)
    (by rw [norm_shift]; unfold T S; omega)
  have f := charge_finish (z := shiftA 0 0) (R := T) h
    (by rw [norm_shift]; unfold T S width; omega)
  rw [once,encoding,charge_nil,limit]
  change _ ≤ 100*S*fee T+100*S+100+0
  rw [Nat.succ_mul] at pr
  rw [←Nat.mul_assoc,Nat.mul_comm u 3,Nat.mul_assoc] at f
  simp only [Nat.mul_assoc 100,show S=m+n+u+v+1 from rfl,Nat.add_mul,one_mul]
  omega

end Macro
end ExpLUTSaved.Uniform.Batch
