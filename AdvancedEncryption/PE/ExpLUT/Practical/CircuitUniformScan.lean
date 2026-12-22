import PE.ExpLUT.Practical.CircuitUniformInvoke

/-! A variable-length branching-program pass. Scratch regions are
independent of the loaded data and are reused at every layer. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

structure Scan where
  fixed : ℕ
  col : ℕ
  row : ℕ
  seed : List Bool
  kernel : Kernel

def cut (x : List Bool) (a b : ℕ) := (x.drop a).take b
theorem slice_cut (s : Mem) (h : a+b ≤ n) :
    cut (slice s m n) a b = slice s (m+a) b := by
  apply List.ext_getElem
  · simp only [cut,List.length_take,List.length_drop,length_slice]; omega
  · intro j hj hy
    simp only [cut,List.getElem_take,List.getElem_drop,get_slice,Nat.add_assoc]

namespace Scan
variable (p : Scan)
def q := p.seed.length
def size (t : ℕ) := p.fixed+(t+1)+t*p.col+t*p.row
def check (m t : ℕ) := m+p.size t
def loc (m t : ℕ) := p.check m t+1+p.q
def work (m t : ℕ) := p.loc m t+1+p.q+1
def left (t i : ℕ) := p.fixed+(t+1)+i*p.col
def right (t i : ℕ) := p.fixed+(t+1)+t*p.col+i*p.row
def width := p.fixed+(2+(p.col+p.row+p.q))

structure Valid (S : Stage) : Prop where
  pos : 0 < p.q
  len : p.kernel.out.length = p.q
  zero : S.coinCount = 0
  input : S.inputBound = p.width
  correct : Correct p.kernel S

def args (m t i : ℕ) : List Ref :=
  refs m p.fixed ++ (lit (decide (i = 0)) :: wire (p.work m t-1) ::
    (refs (m+p.left t i) p.col ++ refs (m+p.right t i) p.row ++ refs (p.loc m t+1) p.q))

def layer (m t i : ℕ) :=
  equal (m+p.fixed) (p.work m t-1) (msbBits (t+1) (i+1)) ++
  invoke (p.loc m t) (p.work m t) (p.args m t i) p.kernel

def init (m t : ℕ) := copyBit (p.check m t) (p.loc m t) :: Param.load (p.loc m t+1) p.seed

def loop (m t : ℕ) := p.init m t ++ (List.range t).flatMap (p.layer m t)

def arg (x : List Bool) (t i : ℕ) (y : List Bool) :=
  cut x 0 p.fixed ++ (decide (i = 0) ::
    decide (cut x p.fixed (t+1) = msbBits (t+1) (i+1)) ::
    (cut x (p.left t i) p.col ++ cut x (p.right t i) p.row ++ y))

def act (S : Stage) (x : List Bool) (t : ℕ) (y : List Bool) (i : ℕ) :=
  if y = [] then [] else S.eval (p.arg x t i y) []

def iterate (S : Stage) (x : List Bool) (t : ℕ) :=
  (List.range t).foldl (p.act S x t) p.seed

theorem arg_len (m t i : ℕ) : (p.args m t i).length = p.width := by simp [args,width]; omega

theorem positions (h : i < t) :
    p.left t i + p.col ≤ p.size t ∧ p.right t i+p.row ≤ p.size t ∧
    p.fixed + (t+1) ≤ p.size t := by
  have l := Nat.mul_le_mul_right p.col h
  have r := Nat.mul_le_mul_right p.row h
  rw [Nat.succ_mul] at l r
  unfold size left right
  omega

theorem bound (m : ℕ) (h : i < t) : ∀ x ∈ p.args m t i, x.addr < p.work m t := by
  intro x hx
  obtain ⟨a,b,c⟩ := p.positions h
  simp only [args,List.mem_append,List.mem_cons] at hx
  rcases hx with e | rfl | rfl | (e|e) | e
  all_goals
    try have := addr_ref e
    simp only [lit,wire,work,loc,check] at *
    omega

theorem keep (s : Mem) (m t i : ℕ) (h : j < p.loc m t) :
    exec (p.layer m t i) s j = s j := by
  rw [layer,exec_append,invoke_keep _ (by unfold work; omega) _ _ h,
    equal_keep _ _ _ (by unfold work; omega)]

theorem preserved (s : Mem) (h : j < p.loc m t) (l : List ℕ) :
    exec (l.flatMap (p.layer m t)) s j = s j := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,exec_append,ih,p.keep _ _ _ _ h]

end Scan
end ExpLUTSaved.Uniform.Depth
