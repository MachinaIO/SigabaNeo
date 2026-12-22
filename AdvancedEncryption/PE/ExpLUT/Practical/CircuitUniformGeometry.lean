import PE.ExpLUT.Practical.CircuitUniformExtension

/-! The first strip of extension slots precedes the retry region. The
other four strips follow all retries, so they shift with its length.
Column groups are contiguous in row-major order. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open FinitePE (columnBits)
open ColumnRetry
open Batch.Indexed (front)
namespace Rows

variable {p : Params} {r j : ℕ}

abbrev size (p : Params) := allocation p 1
def gap (p : Params) := p.W*columnBits p
def row (p : Params) (k : ℕ) := (k - front p) / columnBits p

def loc (p : Params) (r j : ℕ) : Location (size p) := fun k =>
  if k.val < front p then k.val else
  if k.val < front p + gap p then k.val+(row p k.val*r+j)*columnBits p
  else k.val+gap p*r

theorem reg_eq (p : Params) (r : ℕ) : region p r = gap p*r := by
  unfold region gap
  ring

theorem alloc_eq (p : Params) (r : ℕ) : allocation p r = 5*front p+gap p*r := by
  rw [allocation,Extension.tapeBits,reg_eq]
  rfl

theorem size_eq (p : Params) : size p = 5*front p+gap p := by rw [size,alloc_eq,mul_one]

theorem row_lt {k : ℕ} (l : front p ≤ k) (h : k < front p+gap p) : row p k < p.W := by
  unfold gap at h
  have u : 0 < columnBits p := Nat.pos_of_ne_zero (by intro q; rw [q,mul_zero] at h; omega)
  exact (Nat.div_lt_iff_lt_mul u).mpr (by omega)

theorem loc_lt (r j : ℕ) (e : j ≤ r) : At (allocation p (r+1)) (loc p r j) := by
  intro i
  have v := i.isLt.trans_le (size_eq p).le
  rw [alloc_eq,Nat.mul_succ]
  unfold loc
  split
  · omega
  split
  · rename_i b a
    have y := Nat.mul_le_mul_right r (row_lt (not_lt.mp b) a)
    rw [Nat.succ_mul] at y
    have k : (row p i.val*r+j)*columnBits p ≤ gap p*r := by
      rw [gap,Nat.mul_right_comm p.W]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · omega

def pos (i : Fin p.W) (b : Fin (columnBits p)) : Fin (size p) :=
  ⟨front p + i.val*columnBits p + b.val,by
    rw [size_eq]
    have k := Nat.mul_le_mul_right (columnBits p) i.isLt
    rw [Nat.succ_mul] at k
    unfold gap
    omega⟩

theorem pos_lt (i : Fin p.W) (b : Fin (columnBits p)) :
    (pos i b).val < front p+gap p := by
  have k := Nat.mul_le_mul_right (columnBits p) i.isLt
  rw [Nat.succ_mul] at k
  unfold pos gap
  dsimp only
  omega

theorem pos_1 (i : Fin p.W) (b : Fin (columnBits p)) :
    (pos i b).val = start p 1 i.val 0+b.val := by simp [pos,start,front]

theorem row_pos (i : Fin p.W) (b : Fin (columnBits p)) : row p (pos i b).val = i.val := by
  unfold row pos
  dsimp only
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  exact off_add _ _ _ b.isLt

theorem loc_pos (i : Fin p.W) (b : Fin (columnBits p)) :
    loc p r j (pos i b) = start p (r+1) i.val j + b.val := by
  have l : ¬(pos i b).val < front p := by simp [pos]; omega
  rw [loc,ite_eq_right l,ite_eq_left (pos_lt i b),row_pos]
  simp only [pos,start,front]
  ring

theorem pos_pick (i : Fin p.W) (w : List Bool) :
    block (pos i) (pick w (loc p r j)) =
      Extension.slice w (start p (r+1) i.val j) (columnBits p) := by
  funext b
  rw [block,pick,loc_pos]
  simp [Extension.slice,List.getD]

variable (f : Flags (size p)) (x w : List Bool)

def extPos (i : Fin (Extension.slots p)) (t : Fin 5) (b : Fin Extension.width) : Fin (size p) :=
  ⟨Extension.offset (Extension.slots p) (region p 1) i.val t.val + b.val,by
    have k := Batch.Indexed.bound i
    have y := Nat.mul_le_mul_right (front p) t.isLt
    rw [Nat.succ_mul] at y
    rw [size_eq,Extension.offset,reg_eq,mul_one]
    change _ + Batch.Indexed.offset i + _ + b.val < _
    change t.val*front p + _ + _ + b.val < _
    split <;> omega⟩

theorem ext_loc (i : Fin (Extension.slots p)) (t : Fin 5) (b : Fin Extension.width) :
    loc p r j (extPos i t b) =
      Extension.offset (Extension.slots p) (region p (r+1)) i.val t.val + b.val := by
  have k := Batch.Indexed.bound i
  have u : (extPos i t b).val =
      t.val*front p+Batch.Indexed.offset i+(if t.val = 0 then 0 else gap p)+b.val := by
    simp [extPos,Extension.offset,Batch.Indexed.offset,reg_eq,front]
  rw [loc,u,Extension.offset,reg_eq,Nat.mul_succ]
  change _ = t.val*front p+Batch.Indexed.offset i+_+b.val
  by_cases e : t.val = 0
  · simp only [e,ite_true,zero_mul]
    split_ifs <;> omega
  · have a : front p ≤ t.val*front p := Nat.le_mul_of_pos_left _ (by omega)
    simp only [ite_eq_right e]
    split_ifs <;> omega

theorem ext_selected (a : Extension.Profile) (r : ℕ) (v : Word (size p))
    (h : ∀ i t b, v (extPos i t b) = pick w (loc p r 0) (extPos i t b)) :
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p 1) 4 (List.ofFn v)).1 =
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p (r+1)) 4 w).1 := by
  apply congrArg BlockSampler.gather
  funext i
  apply congrArg (Extension.first 5)
  funext t
  apply congrArg (Extension.readCandidate a (Extension.encode p))
  rw [slice_block (extPos i t) (fun _ => rfl)]
  funext b
  rw [block,h,pick,ext_loc]
  simp [Extension.slice,List.getD]

theorem ext_best (a : Extension.Profile) (r : ℕ) :
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p 1) 4
      (List.ofFn (best f x w (loc p r) r))).1 =
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p (r+1)) 4 w).1 := by
  apply ext_selected
  intro i t b
  apply best_fixed
  intro j
  rw [pick,pick,ext_loc,ext_loc]

theorem ext_pick (a : Extension.Profile) (r j : ℕ) :
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p 1) 4
      (List.ofFn (pick w (loc p r j)))).1 =
    (Extension.indexed a (Extension.encode p) (Extension.slots p) (region p (r+1)) 4 w).1 := by
  apply ext_selected
  intro i t b
  rw [pick,pick,ext_loc,ext_loc]

end Rows
end ExpLUTSaved.Uniform.Batch
