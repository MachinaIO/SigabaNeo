import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeaderLaunch

/-!
# Thread ownership in the matrix product kernel

A thread of `raw_matrix_mul_kernel` is fixed by its limb, its output cell, its word
and the term of the inner product that it starts from. `owner` builds the thread
with given coordinates, and the coordinates of a thread determine it. The four
threads that share a limb, a cell and a word lie in one block and differ only in
their term. After the barrier only the thread of term zero stores the output word
`poly t * 1024 + word t`, so each output word has exactly one writer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

variable {rows cols count : ℕ}

/-! ## Arithmetic of the grid -/

private theorem slot_lt {n c z p : ℕ} (hz : z < c) (hp : p < n) : n*z+p < n*c := by
  have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hz)
  rw [Nat.mul_succ] at h
  omega

/-- The flat index of a cell is below the number of cells. -/
theorem cell_lt (i : Fin rows) (j : Fin cols) : cols*i.val+j.val < rows*cols := by
  rw [Nat.mul_comm rows cols]
  exact slot_lt i.isLt j.isLt

private theorem block_lt (z : Fin count) (i : Fin rows) (j : Fin cols) (k : Fin 1024) :
    16*(rows*cols*z.val+(cols*i.val+j.val))+k.val/64 < 16*(rows*cols)*count := by
  have h := slot_lt z.isLt (cell_lt i j)
  have hk := k.isLt
  rw [Nat.mul_assoc 16 (rows*cols) count]
  generalize rows*cols*z.val = a at h ⊢
  generalize rows*cols*count = b at h ⊢
  omega

/-! ## The thread with given coordinates -/

/-- The thread of limb `z`, cell `(i,j)`, word `k` and term `r`. -/
def owner (z : Fin count) (i : Fin rows) (j : Fin cols) (k : Fin 1024) (r : Fin 4) :
    Id rows cols count :=
  (⟨16*(rows*cols*z.val+(cols*i.val+j.val))+k.val/64,block_lt z i j k⟩,
   ⟨r.val*64+k.val%64,by omega⟩)

variable (z : Fin count) (i : Fin rows) (j : Fin cols) (k : Fin 1024) (r : Fin 4)

private theorem owner_tile :
    (owner z i j k r).1.val / 16 = rows*cols*z.val+(cols*i.val+j.val) := by
  have hk := k.isLt
  change (16*(rows*cols*z.val+(cols*i.val+j.val))+k.val/64) / 16 = _
  omega

@[simp] theorem owner_lane : lane (owner z i j k r) = k.val % 64 := by
  change (r.val*64+k.val%64) % 64 = _
  omega

@[simp] theorem owner_term : term (owner z i j k r) = r.val := by
  change (r.val*64+k.val%64) / 64 = _
  omega

@[simp] theorem owner_word : word (owner z i j k r) = k.val := by
  have hk := k.isLt
  rw [word,owner_lane]
  change (16*(rows*cols*z.val+(cols*i.val+j.val))+k.val/64) % 16 * 64 + _ = _
  omega

@[simp] theorem owner_limb : limb (owner z i j k r) = z.val := by
  have pos : 0 < rows*cols := Nat.zero_lt_of_lt (cell_lt i j)
  rw [limb,← Nat.div_div_eq_div_mul,owner_tile,Nat.mul_add_div pos,
    Nat.div_eq_of_lt (cell_lt i j),Nat.add_zero]

@[simp] theorem owner_poly : poly (owner z i j k r) = cols*i.val+j.val := by
  rw [poly,owner_tile,Nat.mul_add_mod,Nat.mod_eq_of_lt (cell_lt i j)]

@[simp] theorem owner_row : row (owner z i j k r) = i.val := by
  rw [row,owner_poly,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,
    Nat.add_zero]

@[simp] theorem owner_col : col (owner z i j k r) = j.val := by
  rw [col,owner_poly,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

/-- The block of an owner does not depend on its term. -/
theorem owner_block (s : Fin 4) : (owner z i j k r).1 = (owner z i j k s).1 := rfl

/-! ## Coordinates determine the thread -/

/-- The block of a thread in terms of its limb, its cell and its word. -/
theorem block_eq (t : Id rows cols count) :
    t.1.val = 16*(rows*cols*limb t+poly t)+word t/64 := by
  have hl := lane_lt t
  have tile : t.1.val / 16 = rows*cols*limb t+poly t := by
    rw [limb,poly,← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod _ _).symm
  unfold word
  omega

/-- The thread index in its block in terms of its term and its word. -/
theorem thread_eq (t : Id rows cols count) : t.2.val = term t*64+word t%64 := by
  have hl := lane_lt t
  unfold word
  unfold lane term at *
  omega

/-- Threads with the same limb, cell and word lie in the same block. -/
theorem same_block {t u : Id rows cols count} (hl : limb t = limb u) (hp : poly t = poly u)
    (hw : word t = word u) : t.1 = u.1 :=
  Fin.ext (by rw [block_eq t,block_eq u,hl,hp,hw])

/-- A thread is determined by its limb, its cell, its word and its term. -/
theorem unique {t u : Id rows cols count} (hl : limb t = limb u) (hp : poly t = poly u)
    (hw : word t = word u) (hr : term t = term u) : t = u :=
  Prod.ext (same_block hl hp hw) (Fin.ext (by rw [thread_eq t,thread_eq u,hw,hr]))

/-- Threads with the same limb, cell and word differ only in their term. -/
theorem eq_of_term {t u : Id rows cols count} (hl : limb t = limb u) (hp : poly t = poly u)
    (hw : word t = word u) : t = u ↔ term t = term u :=
  ⟨fun e => e ▸ rfl,unique hl hp hw⟩

/-- Every thread is the owner of its own coordinates. -/
theorem owner_self (t : Id rows cols count) (hc : 0 < cols) :
    owner ⟨limb t,limb_lt t⟩ ⟨row t,row_lt t hc⟩ ⟨col t,col_lt t hc⟩ ⟨word t,word_lt t⟩
      ⟨term t,term_lt t⟩ = t := by
  refine unique (owner_limb ..) ?_ (owner_word ..) (owner_term ..)
  rw [owner_poly]
  exact Nat.div_add_mod _ _

/-- A thread is the owner of given coordinates exactly when its coordinates agree. -/
theorem eq_owner_iff (t : Id rows cols count) :
    t = owner z i j k r ↔
      limb t = z.val ∧ poly t = cols*i.val+j.val ∧ word t = k.val ∧ term t = r.val := by
  constructor
  · rintro rfl
    exact ⟨owner_limb ..,owner_poly ..,owner_word ..,owner_term ..⟩
  · rintro ⟨hl,hp,hw,hr⟩
    exact unique (hl.trans (owner_limb ..).symm) (hp.trans (owner_poly ..).symm)
      (hw.trans (owner_word ..).symm) (hr.trans (owner_term ..).symm)

/-! ## Threads of one block -/

/-- The thread of term `r` and lane `l` in block `c`. -/
def point (c : Fin (16*(rows*cols)*count)) (r : Fin 4) (l : Fin 64) : Id rows cols count :=
  (c,⟨r.val*64+l.val,by omega⟩)

variable (c : Fin (16*(rows*cols)*count)) (l : Fin 64)

@[simp] theorem point_block : (point c r l).1 = c := rfl

@[simp] theorem point_term : term (point c r l) = r.val := by
  change (r.val*64+l.val) / 64 = _
  omega

@[simp] theorem point_lane : lane (point c r l) = l.val := by
  change (r.val*64+l.val) % 64 = _
  omega

@[simp] theorem point_word : word (point c r l) = c.val % 16 * 64 + l.val := by
  rw [word,point_lane]
  rfl

@[simp] theorem point_limb : limb (point c r l) = c.val / (16*(rows*cols)) := rfl

@[simp] theorem point_poly : poly (point c r l) = c.val / 16 % (rows*cols) := rfl

/-- Every thread is the point of its term and its lane in its block. -/
theorem point_self (t : Id rows cols count) :
    point t.1 ⟨term t,term_lt t⟩ ⟨lane t,lane_lt t⟩ = t :=
  Prod.ext rfl (Fin.ext (Nat.div_add_mod' _ _))

/-- The points of a block are distinct. -/
theorem point_inj {r s : Fin 4} {l m : Fin 64} (e : point c r l = point c s m) :
    r = s ∧ l = m := by
  have h : r.val*64+l.val = s.val*64+m.val := congrArg (fun t => t.2.val) e
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

/-- The owner of a word is the point of its lane in the block of the word. -/
theorem owner_point :
    owner z i j k r = point (owner z i j k r).1 r ⟨k.val%64,Nat.mod_lt _ (by decide)⟩ := rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
