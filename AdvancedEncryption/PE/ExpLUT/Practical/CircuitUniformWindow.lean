import PE.ExpLUT.Practical.CircuitUniformRawInstances

/-! Read and write windows of physical memory. Sources can be literal
bits or wires and may be scattered across the input. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

def slice (s : Mem) (z n : ℕ) := (List.range n).map fun i => s (z+i)
@[simp] theorem length_slice (s : Mem) (z n : ℕ) : (slice s z n).length = n := by simp [slice]
@[simp] theorem get_slice (s : Mem) (z : ℕ) (h : i < (slice s z n).length) :
    (slice s z n)[i] = s (z+i) := by simp [slice]

theorem slice_cons (s : Mem) (z n : ℕ) :
    slice s z (n+1) = s z :: slice s (z+1) n := by
  simp [slice,List.range_succ_eq_map,Nat.add_comm,Nat.add_left_comm]

def refs (z n : ℕ) : List Ref := (List.range n).map fun i => ⟨z+i,none⟩
def wire (z : ℕ) : Ref := ⟨z,none⟩
def lit (x : Bool) : Ref := ⟨0,some x⟩
def read (s : Mem) (l : List Ref) := l.map (Ref.read s)
@[simp] theorem read_refs (s : Mem) (z n : ℕ) : read s (refs z n) = slice s z n := by
  simp [read,refs,slice,Ref.read]
@[simp] theorem len_refs (z n : ℕ) : (refs z n).length = n := by simp [refs]
@[simp] theorem read_cat (s : Mem) (l k : List Ref) :
    read s (l++k) = read s l ++ read s k := List.map_append
@[simp] theorem read_one (s : Mem) (v : Ref) (k : List Ref) :
    read s (v::k) = v.read s :: read s k := rfl

def transfer (d : ℕ) (x : Ref) : Bin :=
  ⟨x.addr,x.addr,Recipe.table fun a _ => x.lit.getD a,d⟩
def copy (z : ℕ) (xs : List Ref) := xs.zipIdx z |>.map fun t => transfer t.2 t.1

theorem transfer_run (s : Mem) (d : ℕ) (x : Ref) :
    Bin.run s (transfer d x) = Function.update s d (x.read s) := by simp [transfer,Ref.read,Bin.run]

variable {xs : List Ref}
theorem copy_keep (s : Mem) (h : i < z ∨ z+xs.length ≤ i) :
    exec (copy z xs) s i = s i := by
  apply exec_keep
  intro y e
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp e
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp k
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx,transfer]
  omega

theorem copied (s : Mem) (h : ∀ x ∈ xs, x.addr < z ∨ z+xs.length ≤ x.addr) :
    slice (exec (copy z xs) s) z xs.length = read s xs := by
  induction xs generalizing z s with
  | nil => simp [slice,read]
  | cons x xs ih =>
    simp only [List.length_cons] at h ⊢
    rw [copy,List.zipIdx_cons,List.map_cons,exec_cons,←copy,transfer_run,slice_cons,
      copy_keep _ (Or.inl (Nat.lt_succ_self _)),Function.update_self,ih]
    · rw [read_one]
      congr 1
      apply List.map_congr_left
      intro y hy
      have := h y (by simp [hy])
      simp only [Ref.read,Function.update_of_ne (show y.addr ≠ z by omega)]
    · intro y hy
      have := h y (by simp [hy])
      omega

theorem copied_above (z : ℕ) (s : Mem) (h : ∀ x ∈ xs, x.addr < z) :
    slice (exec (copy z xs) s) z xs.length = read s xs :=
  copied s (fun x hx => Or.inl (h x hx))

theorem copied_below (z : ℕ) (s : Mem) (h : ∀ x ∈ xs, z+xs.length ≤ x.addr) :
    slice (exec (copy z xs) s) z xs.length = read s xs :=
  copied s (fun x hx => Or.inr (h x hx))

theorem addr_ref {x : Ref} (h : x ∈ refs z n) : z ≤ x.addr ∧ x.addr < z+n := by
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp h
  simp only [List.mem_range] at k
  dsimp; omega

theorem eq_slice (s : Mem) (xs : List Bool) (h : xs.length = n)
    (e : ∀ j, j < n → s (z+j) = xs[j]?.getD false) : slice s z n = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro j hj hk
    rw [get_slice,e _ (by omega),List.getElem?_eq_getElem hk]; rfl

theorem slice_eq (s y : Mem) (h : ∀ i, z ≤ i → i < z+n → s i = y i) :
    slice s z n = slice y z n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [length_slice] at hi
    rw [get_slice,get_slice,h _ (by omega) (by omega)]

end ExpLUTSaved.Uniform.Depth
