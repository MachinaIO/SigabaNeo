import PE.ExpLUT.Practical.CircuitFast.Complex

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)

/-- One selected output of the radix-two network. Every product uses
four separate truncating divisions before either component is added. -/
def tree (n : ℕ) (r : Words) (x : ℕ → Pair) : ℕ → ℕ → ℕ → Pair
  | 0,b,_ => x b
  | k+1,b,j =>
    let i := j % 2^k
    let left := tree n r x k b i
    let right := (tree n r x k (b+2^k) i).times (.constant (r (i*(2*n / 2^(k+1)))))
    if j < 2^k then left.plus right else left.minus right

theorem tree_ok (r : Words) (x : ℕ → Pair) (d b j : ℕ) :
    Pair.read σ (tree n r x d b j) = rawStages n r (fun i => Pair.read σ (x i)) d b j := by
  induction d generalizing b j with
  | zero => rfl
  | succ k ih =>
    rw [tree,rawStages]
    split <;> simp only [Pair.plus_ok,Pair.minus_ok,Pair.times_ok,Pair.constant_ok,ih]

def fwd (d : ℕ) (x : Fin n → Pair) (j : Fin n) :=
  let r := rawRoots n d
  tree n r (fun i => (get x (rev (d+1) i)).times (.constant (r (rev (d+1) i)))) (d+1) 0 j

def inv (d : ℕ) (x : Fin n → Pair) (j : Fin n) :=
  let r := fun i => IntegerLDL.adj (rawRoots n d i)
  let y := tree n r (fun i => get x (rev (d+1) i)) (d+1) 0 j
  (y.times (.constant (r j))).divide (.lit (↑n*rawOne))

theorem fwd_ok (d : ℕ) (x : Fin n → Pair) :
    readVec σ (fwd d x) = rawForward d (readVec σ x) := by
  funext j
  simp only [readVec,fwd,tree_ok,Pair.times_ok,get_ok,Pair.constant_ok,rawForward]

theorem inv_ok (d : ℕ) (x : Fin n → Pair) :
    readVec σ (inv d x) = rawInverse d (readVec σ x) := by
  funext j
  simp only [readVec,inv,Pair.divide_ok,ZExpr.lit_ok,Pair.times_ok,tree_ok,get_ok,
    Pair.constant_ok,rawInverse,rawBefore]

def inputs (w n : ℕ) (i : Fin n) : Pair :=
  ⟨⟨w,.var (2*i.val)⟩,⟨w,.var (2*i.val+1)⟩⟩

end
end ExpLUTSaved.KeyNet.Fast.Emit
