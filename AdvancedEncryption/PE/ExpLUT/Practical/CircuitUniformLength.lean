import PE.ExpLUT.Practical.CircuitUniformFamily

/-! Account for every frame and separator of the TM input encoding.
The norm of an address is the sum of its four unary coefficients. -/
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
open Turing.MultiTapeTM
open Assembler (lit truth)
variable {m n u v R : ℕ}

def norm (x : Addr) := addr x 1 1
def charge (c : Code) := (c.map fun a => 2*(encAtom a).length+1).sum
theorem charge_eq (c : Code) : (encCode c).length = charge c :=
  Turing.MultiTapeTM.length_encList _ _
def fee (R : ℕ) := 4*R+66

@[simp] theorem norm_plus (x : Addr) (n : ℕ) : norm (plus x n) = norm x+n := addr_plus _ _ _ _
@[simp] theorem norm_shift (a b : ℕ) : norm (shiftA a b) = a+b := by simp [norm]
@[simp] theorem charge_nil : charge [] = 0 := rfl
@[simp] theorem charge_add (a b : Code) : charge (a++b) = charge a+charge b := by
  simp [charge]

theorem charge_unit {a : Atom} (h : a.1.length ≤ 14) (l : norm a.2 ≤ R) :
    charge [a] ≤ fee R := by
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,encAtom,encAddr,length_encPair,encBits_apply,encUnary_apply,List.length_replicate,fee]
  simp [norm,addr] at l
  omega

theorem flat {α : Type} {f : α → Code} {l : List α} (b : ℕ)
    (h : ∀ i ∈ l, charge (f i) ≤ b) : charge (l.flatMap f) ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,charge_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i e => h i (List.mem_cons_of_mem _ e))) (h a List.mem_cons_self)

theorem mapped {α : Type} {f : α → Atom} {l : List α}
    (h : ∀ i ∈ l, charge [f i] ≤ fee R) : charge (l.map f) ≤ l.length*fee R := by
  have e : l.map f = l.flatMap (fun i => [f i]) := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih (fun i h' => h i (List.mem_cons_of_mem _ h'))]
  rw [e]
  exact flat _ h

theorem charge_op {x y z : Addr} (f : Recipe.Table) (a : norm x ≤ R) (b : norm y ≤ R)
    (c : norm z ≤ R) : charge (op x y f z) ≤ 3*fee R := by
  have l := charge_unit (a := (Assembler.Op.load.tag ++ lit none,x)) (by simp [Assembler.Op.tag,Assembler.Op.code]) a
  have t := charge_unit (a := (Assembler.Op.combine.tag ++ truth f ++ lit none,y))
    (by simp [Assembler.Op.tag,Assembler.Op.code,truth]) b
  have k := charge_unit (a := (Assembler.Op.save.tag,z)) (by simp [Assembler.Op.tag,Assembler.Op.code]) c
  rw [show op x y f z = [(Assembler.Op.load.tag ++ lit none,x)] ++
    [(Assembler.Op.combine.tag ++ truth f ++ lit none,y)] ++ [(Assembler.Op.save.tag,z)] from rfl,charge_add,charge_add]
  omega

theorem charge_pre {z : Addr} (h : norm z+n ≤ R) :
    charge (pre z n) ≤ (n+1)*fee R := by
  rw [pre,charge_add,Nat.succ_mul]
  apply Nat.add_le_add
  · apply (mapped (R := R) (l := List.range n) (f := fun i => (Assembler.Op.copy.tag,plus z i)) ?_).trans
    · simp
    intro i e
    apply charge_unit (by simp [Assembler.Op.tag,Assembler.Op.code])
    have := List.mem_range.mp e
    dsimp only
    rw [norm_plus]
    omega
  · exact charge_unit (by simp [Assembler.Op.tag,Assembler.Op.code]) ((norm_plus _ _).trans_le h)

theorem charge_copy {z : Addr} {d : Fin m → Addr} (l : norm z+m ≤ R)
    (h : ∀ i, norm (d i) ≤ R) : charge (copies z d) ≤ m*(3*fee R) := by
  unfold copies
  refine (flat (3*fee R) ?_).trans (by simp)
  intro i _
  exact charge_op _ (h i) (h i) ((norm_plus _ _).trans_le
    ((Nat.add_le_add_left i.isLt.le _).trans l))

theorem charge_ops {z : Addr} {xs : List Bin} (h : ∀ x ∈ xs, x.top ≤ u)
    (l : norm z+u ≤ R) : charge (xs.flatMap (atBase z)) ≤ xs.length*(3*fee R) := by
  apply flat
  intro x e
  specialize h x e
  unfold Bin.top at h
  unfold atBase
  apply charge_op <;> rw [norm_plus] <;> omega

theorem charge_put {z : Addr} {x : Ref} (l : norm z+x.addr ≤ R) (k : Assembler.Op) :
    charge [put z x k] ≤ fee R := by
  apply charge_unit _ ((norm_plus _ _).trans_le l)
  simp [put,Assembler.Op.tag]
  have := k.code.isLt
  omega

structure Small (k : Kernel) (R u v : ℕ) : Prop where
  steps : k.ops.length ≤ u
  output : k.out.length ≤ v
  ops : ∀ x ∈ k.ops, x.top ≤ R
  guard : k.flag.addr ≤ R
  out : ∀ x ∈ k.out, x.addr ≤ R

theorem small_file {s : Stage} {b : File s.coinCount s.inputBound u} (h : Valid s u b) :
    Small (Kernel.of b) (width s.coinCount s.inputBound u) u s.outputBound := by
  refine ⟨by simpa [Kernel.of] using h.operations,by simp [Kernel.of,h.outputs],?_,
    Nat.le_of_lt_succ b.guard.addr.isLt,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact max_le (max_le (Nat.le_of_lt_succ i.a.addr.isLt)
      (Nat.le_of_lt_succ i.b.addr.isLt)) (Nat.le_of_lt_succ i.dst.isLt)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.le_of_lt_succ i.addr.isLt

theorem charge_finish {k : Kernel} {z : Addr} {w : ℕ} (h : Small k w u v) (l : norm z+w ≤ R) :
    charge (finish z k) ≤ u*(3*fee R)+fee R+v*fee R := by
  rw [finish,charge_add,charge_add]
  refine Nat.add_le_add (Nat.add_le_add ((charge_ops h.ops l).trans
    (Nat.mul_le_mul_right _ h.steps)) (charge_put ((Nat.add_le_add_left h.guard _).trans l) _))
    ((mapped ?_).trans (Nat.mul_le_mul_right _ h.output))
  exact fun x e => charge_put ((Nat.add_le_add_left (h.out x e) _).trans l) _

theorem encoding (M b n r : ℕ) (x y z : Code) :
    (encCall (((M,b,n),x,y,z),r)).length =
      2*(2*(2*M+1+(2*b+1+n))+1+(2*charge x+1+(2*charge y+1+charge z)))+1+r := by
  simp only [encCall,encBook,length_encPair,encUnary_apply,List.length_replicate,charge_eq]

end Macro
end ExpLUTSaved.Uniform.Batch
