import PE.ExpLUT.Practical.CircuitUniformMachine

/-! Lengths of both serialized streams, and the cost of the fixed assembler.
Addresses are unary, so the degree doubles on serialization. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open ExpLUTSaved.Recipe
variable {r m n u d : ℕ} {s : Stage} {x : Image} {B : ℕ → Image} {S : ℕ → Stage}

private theorem flatBound {α : Type} (xs : List α) (f : α → List Bool) (b : ℕ)
    (h : ∀ a, (f a).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h _)

theorem row_bound (i : Step r) : (row i).length ≤ 2*r+11 := by
  simp [row,ref,rhs]
  omega

theorem ref_bound (i : Source r) : (ref i).length ≤ r+3 := by
  simp [ref]
  omega

theorem print_bound (i : Source r) : (printRef i).length ≤ r+4 :=
  Nat.succ_le_succ (ref_bound _)

theorem cmd_bound (i : Cmd r) : i.bits.length ≤ r+15 := by
  cases i <;> simp [Cmd.bits,Op.tag,Op.code,ref,rhs] <;> omega

def srcBound (m n u b : ℕ) :=
  let r := width m n u
  m+1+(r+1)+(n+1)+u*(2*r+11)+(r+4)+b*(r+4)+1

theorem source_bound (v : x.Realizes s) :
    (source x.file).length ≤ srcBound x.coins x.inputs x.budget x.file.outputs.length := by
  simp only [source,List.length_append,unary_length,List.length_cons,List.length_nil,srcBound]
  have h := (flatBound x.file.steps row _ row_bound).trans (Nat.mul_le_mul_right _ v.steps)
  have e := ref_bound x.file.guard
  have a := flatBound x.file.outputs printRef _ print_bound
  omega

theorem dump_bound (b : File m n u) :
    (dump b).bits.length ≤ m+1+(width m n u+1)+(expand b).length*(width m n u+15) := by
  have gl : (expand b).length = (dump b).commands.length := by
    exact (congrArg List.length (dump_gates b)).symm.trans (List.length_map Cmd.gate)
  rw [gl,Dump.bits,List.length_append,List.length_append,
    unary_length,unary_length]
  exact Nat.add_le_add le_rfl (flatBound _ _ _ cmd_bound)

local notation "cn" => PolyCost.const

theorem width_poly (h : Image.Growth B d) :
    PolyCost (fun i => width (B i).coins (B i).inputs (B i).budget) d :=
  (((h.coins.add h.inputs).add (cn 1)).add h.budget).weaken (by simp)

theorem source_poly (h : Image.Growth B d) (ok : ∀ i, (B i).Realizes (S i)) :
    PolyCost (fun i => (source (B i).file).length) (2*d) := by
  have r := width_poly h
  have o := cn 1
  have m := ((h.coins.add o).add (r.add o)).add (h.inputs.add o)
  have b := r.add (cn 4)
  have u := h.budget.mul (((cn 2).mul r).add (cn 11))
  exact (((((m.add u).add b).add (h.outputs.mul b)).add o).weaken (b := 2*d)
    (by simp; omega)).mono (fun i => source_bound (ok i))

theorem dump_poly (h : Image.Growth B d) (ok : ∀ i, (B i).Realizes (S i)) :
    PolyCost (fun i => (dump (B i).file).bits.length) (2*d) := by
  have r := width_poly h
  have g := (h.resources ok).gates
  have a := (h.coins.add (cn 1)).add (r.add (cn 1))
  exact ((a.add (g.mul (r.add (cn 15)))).weaken (b := 2*d) (by simp; omega)).mono
    (fun i => dump_bound (B i).file)

theorem machine_poly (h : Image.Growth B d) (ok : ∀ i, (B i).Realizes (S i)) :
    PolyCost (fun i => (machine (source (B i).file).length).cost) (4*d) := by
  have a := source_poly h ok
  simp only [cost]
  exact ((a.mul (((cn 2).mul a).add (cn 50))).add (cn _)).weaken (by simp; omega)

end ExpLUTSaved.Uniform.Assembler
