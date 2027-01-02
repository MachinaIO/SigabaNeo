import SigabaNeoStd.GPU.Checked
import SigabaNeoStd.GPU.WordArray
import SigabaNeoStd.Lattices.GPU.Runtime.Compare
import SigabaNeoStd.Lattices.GPU.Runtime.Select
import SigabaNeoStd.Lattices.GPU.Runtime.Window

/-! Physical launches for the unreduced array operations. The controller
binds the runtime operand bytes at each call. The only way back from a
launch is the faithful word-array port. -/
namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
open SigabaNeo.Hardware.WordArray
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


structure HasImages (l : List Artifact) : Prop where
  select : selectArt ∈ l
  add : widenAddArt ∈ l
  dot : windowDotArt ∈ l
  compare : wideLtArt ∈ l
  pop : bitCountArt ∈ l

/-- The transfer size controls the tiling, independently of the logical
array length, degree, modulus, and number of random bits. -/
def capacity : ℕ := 2^20

theorem capacity_pos : 0 < capacity := by decide

structure Size (n : ℕ) : Prop where
  pos : 0 < n
  bound : n ≤ capacity

variable {n t a : ℕ} {l : List Artifact} {art : Artifact} {f : ℕ → UInt64}

theorem Size.fits (h : Size n) : Wide.Fits n :=
  ⟨h.pos, h.bound.trans (by decide : capacity ≤ (2^31-1)*256)⟩

theorem Size.page {c : ℕ} (j : Checked.Page n c) (hc : Size c) : Size (Checked.Page.size j) :=
  ⟨Checked.Page.positive j hc.pos,(Checked.Page.limit j).trans hc.bound⟩

/-- A batch has room for this many rows of width n. -/
def parallel (n : ℕ) := capacity/n

theorem Size.parallel_size (h : Size n) : Size (parallel n) :=
  ⟨Nat.div_pos h.bound h.pos,Nat.div_le_self _ _⟩

theorem Size.packed (h : Size n) (le : n ≤ t) {g : ℕ} (pos : 0 < g) (limit : g ≤ parallel t) :
    Size (n*g) :=
  ⟨Nat.mul_pos h.pos pos,(Nat.mul_le_mul le limit).trans (Nat.mul_div_le _ _)⟩

def call (n : ℕ) (params : List UInt64) (inputs : Fin a → ByteArray) : Call a :=
  ⟨Grid.config (Grid.blocksFor n),params,inputs,Pointwise.sizes n,0⟩

structure Launch (n : ℕ) (art : Artifact) (f : ℕ → UInt64) where
  pos : 0 < n
  arity : ℕ
  args : Call arity
  admissible : args.Fits 0
  runs : ∃ prog, decodePtx art = some prog ∧
    args.Executes prog ByteArray.empty (Reply.single 0 (ofWords n f)) .interleaved

/-- Return an explicit view so Lean constructs the backing array when
creating the view. A curried accessor would rebuild it on every lookup. -/
structure Arrays.View (α : Type) where
  get : ℕ → α

/-- Materialize the prefix used more than once by a packer or a batch.
The original function still determines the value outside that prefix. -/
def Arrays.memo {α : Type} (n : ℕ) (x : ℕ → α) : Arrays.View α :=
  let a := Array.ofFn fun i : Fin n => x i
  ⟨fun i => if h : i < n then a[i]'(by simpa only [a,Array.size_ofFn] using h) else x i⟩

theorem Arrays.memo_eq {α : Type} (n : ℕ) (x : ℕ → α) : (Arrays.memo n x).get = x := by
  funext i
  simp [Arrays.memo]

namespace Launch

variable (p : Launch n art f)

/-- Only the model evaluates this cache. A real submission uses the call
and decodes the bytes from the device. -/
def kernel :=
  { vectorKernel p.pos art (fun _ : Env [] => p.args) 0 (fun _ _ => f) with
    run := fun _ _ => output p.pos (Arrays.memo n f).get }

theorem correct : p.kernel.Realizes .interleaved := by
  obtain ⟨prog,hd,hr⟩ := p.runs
  rw [kernel,Arrays.memo_eq]
  refine vector_realizes hd (fun _ => p.admissible) ?_
  intro x b hb
  rw [empty_of_size hb]
  exact hr

def submit (member : art ∈ l) : Checked l (ℕ → UInt64) where
  plan := (LaunchPlan.invoke p.kernel .interleaved .nil ByteArray.empty rfl p.correct).map
    (fun out i => Unsigned.wordAt (out.get .here).data i)
  registered := by
    rw [LaunchPlan.count_map]
    exact (ite_eq_left member : (if art ∈ l then (0:ℕ) else 1) = 0)
  run bus := do
    let bytes ← bus.submit p.kernel .nil ByteArray.empty
    return wordAt bytes
  agreement _ := by
    intro _ _
    simp only [Transport.model,pure_bind,LaunchPlan.eval_map,LaunchPlan.eval]
    exact congrArg Pure.pure (funext (wordAt_buffer (n := n)
      ((p.kernel.run .nil ByteArray.empty).get .here).data))

theorem value (member : art ∈ l) {i : ℕ} (hi : i < n) :
    (p.submit member).value i = f i := by
  simp only [submit,Checked.value,LaunchPlan.eval_map,kernel,Arrays.memo_eq]
  exact read_packWords f _ hi

theorem count (member : art ∈ l) :
    (p.submit member).plan.count (fun _ => 1) = 1 := by
  rw [submit,LaunchPlan.count_map]; rfl

end Launch

namespace Tile

def shape (n t : ℕ) (groups : ℕ := 1) : Wide.Shape := ⟨n,groups,t,1,[8,0]⟩

@[simp] theorem shape_count (n t : ℕ) : (shape n t).count = n := Nat.mul_one _
@[simp] theorem shape_width (n t : ℕ) : (shape n t).width = t := Nat.mul_one _
@[simp] theorem shape_size (n t : ℕ) : (shape n t).size = n*t := by simp [Wide.Shape.size]

theorem grouped (hn : Size n) (ht : Size t) : Wide.Groups (shape n t) := by
  refine ⟨by rw [shape_count]; exact hn.fits,by rw [shape_width]; exact ht.pos,?_⟩
  rw [shape_width]; exact ht.fits.small

def selShape (n : ℕ) : Select.Shape := ⟨n,1,1,[0],1⟩

@[simp] theorem sel_count (n : ℕ) : (selShape n).count = n := by simp [Select.Shape.count,selShape]

theorem valid (hn : Size n) : (selShape n).Valid := by
  refine ⟨?_,?_,Nat.zero_lt_one,?_⟩
  · rw [sel_count]; exact hn.pos
  · rw [sel_count]; exact hn.fits.limit
  · exact one_dvd _

private theorem flags_size (a : Select.Data) :
    ((selShape n).flags a).size = n := by
  simp only [Select.Shape.flags,ByteArray.size,Array.size_ofFn,sel_count]
  exact Nat.div_one _

private theorem params (n t : ℕ) : (shape n t).params.length = 6 := rfl

private theorem bound (hn : Size n) : n ≤ 2^20 := hn.bound

private theorem product (hn : Size n) (ht : Size t) : n*t ≤ 2^40 :=
  (Nat.mul_le_mul (bound hn) (bound ht)).trans (by decide)

private theorem flat (hn : Size n) : Wide.Fits (shape n 1).size := by
  rw [shape_size,Nat.mul_one]; exact hn.fits

def select (hn : Size n) (a : Select.Data) : Launch n selectArt ((selShape n).output a) where
  pos := hn.pos
  arity := 3
  args := call n (selShape n).params ((selShape n).inputs a)
  admissible := by
    have hp : (selShape n).params.length = 7 := rfl
    have h := bound hn
    simp only [call,Call.Fits,Pointwise.sizes,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty, Select.Shape.inputs, Matrix.cons_val_zero,Matrix.cons_val_succ,
      hp, flags_size,ofWords_size,sel_count]
    omega
  runs := by
    refine ⟨select_prog,select_ptx_decoded,?_⟩
    simpa only [sel_count] using! Select.terminates (selShape n) a (valid hn)

def add (hn : Size n) (x y : ℕ → UInt64) : Launch n widenAddArt (Wide.sum x y) where
  pos := hn.pos
  arity := 2
  args := call n (shape n 1).params (Wide.sumInputs n x y)
  admissible := by
    have h := bound hn
    simp only [call,Call.Fits,Pointwise.sizes,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty, Wide.sumInputs,Matrix.cons_val_zero,Matrix.cons_val_succ,
      params,ofDwords_size]
    omega
  runs := by
    refine ⟨widenAdd_prog,widenAdd_ptx_decoded,?_⟩
    simpa only [shape_size,Nat.mul_one] using! Wide.add_terminates (shape n 1) x y (flat hn)

def pop (hn : Size n) (x : ℕ → UInt64) : Launch n bitCountArt (Wide.pop x) where
  pos := hn.pos
  arity := 1
  args := call n (shape n 1).params (fun _ => ofWords n x)
  admissible := by
    have h := bound hn
    simp only [call,Call.Fits,Pointwise.sizes,Fintype.sum_unique,ofWords_size,params]
    omega
  runs := by
    refine ⟨bitCount_prog,bitCount_ptx_decoded,?_⟩
    simpa only [shape_size,Nat.mul_one] using! Wide.pop_terminates (shape n 1) x (flat hn)

def compare (hn : Size n) (ht : Size t) (x y : ℕ → UInt64) :
    Launch n wideLtArt (Wide.compareWords (shape n t) x y) where
  pos := hn.pos
  arity := 2
  args := call n (shape n t).params (Wide.compareInputs (shape n t) x y)
  admissible := by
    have h := bound hn
    have hb := product hn ht
    simp only [call,Call.Fits,Pointwise.sizes,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty, Wide.compareInputs, Matrix.cons_val_zero,Matrix.cons_val_succ,
      params,ofWords_size,shape_size]
    omega
  runs := by
    have mem : (shape n t).size < 2^60 := by
      rw [shape_size]; exact lt_of_le_of_lt (product hn ht) (by decide)
    refine ⟨wideLt_prog,wideLt_ptx_decoded,?_⟩
    simpa only [shape_count] using! Wide.Compare.terminates (shape n t) x y (grouped hn ht) mem

def dot {g : ℕ} (hn : Size (n*g)) (ht : Size t) (htg : Size (t*g)) (x y : ℕ → UInt64) :
    Launch (n*g) windowDotArt (Wide.Window.output (shape n t g) x y) where
  pos := hn.pos
  arity := 2
  args := call (n*g) (shape n t g).params (Wide.Window.inputs (shape n t g) x y)
  admissible := by
    have h := bound hn
    have htg' : g*t ≤ 2^20 := by rw [Nat.mul_comm]; exact bound htg
    have g' := Nat.mul_le_mul_left g (Nat.sub_le t 1)
    have w : (shape n t g).width = t := Nat.mul_one _
    have p : (shape n t g).params.length = 6 := rfl
    have c : (shape n t g).cols = g := rfl
    have a : (shape n t g).count = n*g := rfl
    simp only [call,Call.Fits,Pointwise.sizes,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty, Wide.Window.inputs, Matrix.cons_val_zero,Matrix.cons_val_succ,
      p,Wide.halfWords_size,w,c,a]
    omega
  runs := by
    have ok : Wide.Groups (shape n t g) := by
      have w : (shape n t g).width = t := Nat.mul_one _
      exact ⟨hn.fits,by rw [w]; exact ht.pos,by rw [w]; exact ht.fits.small⟩
    exact ⟨windowDot_prog,windowDot_ptx_decoded,Wide.Window.terminates (shape n t g) x y ok⟩

end Tile
end SigabaNeo.Lattices.GPU.Runtime
