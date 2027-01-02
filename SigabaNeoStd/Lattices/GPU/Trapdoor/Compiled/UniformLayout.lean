import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformState
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformValues
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane

/-! # Key sampler layout and disjoint slices of the word tape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (q : Args)

def publicSize := q.s.count*q.s.m*q.s.n
def publicCount := q.s.m*q.s.n

def pub (tape : WordTape) (i : ℕ) : Word.Edit :=
  ⟨6,q.s.row+8*q.publicIndex i,8,(publicDraw q.s tape q.m q.tower i).getD 0⟩

def limb (tape : WordTape) (i j : ℕ) : Word.Edit :=
  ⟨6,q.s.secret j+4*i,4,residueOf (if j = 0 then main else aux) (centered q.s tape i)⟩

def tmp (tape : WordTape) (i : ℕ) : Word.Edit :=
  ⟨3,0+8*i,8,residueOf q.m.p (centered q.s tape i)⟩

def first (tape : WordTape) (i : ℕ) :=
  if i < q.publicCount then [q.pub tape i] else []

def scratch (tape : WordTape) (i : ℕ) :=
  if q.tower = 0 then [q.limb tape i 0,q.limb tape i 1] else []

def edits (tape : WordTape) (i : ℕ) := q.first tape i ++ q.scratch tape i ++ [q.tmp tape i]

def publicFlag (tape : WordTape) (i : ℕ) :=
  if i < q.publicCount then flag (publicDraw q.s tape q.m q.tower i) else 0

def secretFlag (tape : WordTape) (i : ℕ) :=
  if q.tower = 0 then flag (SigabaNeo.Lattices.GPU.Trapdoor.Uniform.secret q.s tape i) else 0

def report (tape : WordTape) (i : ℕ) := max (q.publicFlag tape i) (q.secretFlag tape i)

def extra (l : Loc) := Word.Param l ∨ bytes 4 0 (8*q.s.keyWords) l ∨
  (q.tower ≠ 0 ∧ bytes 6 (q.s.secret 0) (4*q.count) l)

def read (tape : WordTape) (i : ℕ) (l : Loc) :=
  q.extra l ∨ (i < q.count ∧ Word.touches (q.edits tape i) l)

structure Regions (heap : List Alloc) : Prop where
  tape : Region heap 4 0 8 q.s.keyWords q.coins
  row : Region heap 6 q.s.row 8 q.publicSize (q.key+q.s.row)
  lower : Region heap 6 (q.s.secret 0) 4 q.count (q.key+q.s.secret 0)
  upper : Region heap 6 (q.s.secret 1) 4 q.count (q.key+q.s.secret 1)
  tmp : Region heap 3 0 8 q.count q.temp
  status : Region heap 6 q.s.keyStatus 4 1 (q.key+q.s.keyStatus)

variable {q} {tape : WordTape} {i j : ℕ}

theorem Valid.public_le (h : q.Valid) : q.publicCount ≤ q.count := by
  have e := Nat.mul_le_mul_right q.s.n h.shape.width_pos
  rw [Nat.one_mul] at e
  exact Nat.mul_le_mul_left _ e

theorem publicIndex_eq (q : Args) (i : ℕ) :
    q.publicIndex i = Plane.cell q.s.n q.s.count i q.tower := by
  rw [publicIndex,pubIndex,Plane.cell_eq]
  ring

theorem Valid.index_lt (h : q.Valid) (hi : i < q.publicCount) : q.publicIndex i < q.publicSize := by
  rw [publicIndex_eq]
  exact Plane.cell_lt h.shape.n_pos hi h.tower

theorem Valid.index_inj (h : q.Valid) (e : q.publicIndex i = q.publicIndex j) : i = j := by
  rw [publicIndex_eq,publicIndex_eq] at e
  exact (Plane.unique h.shape.n_pos h.tower h.tower e).1

theorem keyWords (q : Args) :
    q.s.keyWords = q.publicSize*q.s.sampling.publicTrials+q.count*q.s.sampling.secretTrials := by
  unfold Shape.keyWords publicSize count cells
  ring

theorem Valid.public_bound (h : q.Valid) (hi : i < q.publicCount) :
    q.publicStart i+q.s.sampling.publicTrials ≤ q.s.keyWords := by
  have lt := Nat.mul_le_mul_right q.s.sampling.publicTrials (h.index_lt hi)
  rw [Nat.succ_mul] at lt
  rw [keyWords,publicStart]
  omega

theorem secret_bound (hi : i < q.count) :
    secretStart q.s i+q.s.sampling.secretTrials ≤ q.s.keyWords := by
  have lt := Nat.mul_le_mul_right q.s.sampling.secretTrials hi
  rw [Nat.succ_mul] at lt
  have eq : q.s.n*q.s.m*q.s.sampling.publicTrials*q.s.count =
      q.publicSize*q.s.sampling.publicTrials := by unfold publicSize; ring
  rw [keyWords,secretStart,eq]
  omega

theorem public_end (q : Args) : q.s.row+8*q.publicSize ≤ q.s.secret 0 := by
  have hm : q.s.m ≤ q.s.dim := Nat.le_add_right _ _
  have e := Nat.mul_le_mul_left q.s.count (Nat.mul_le_mul_right q.s.n hm)
  rw [← Nat.mul_assoc,Nat.mul_comm q.s.count (q.s.dim*q.s.n)] at e
  unfold publicSize Shape.secret coords
  rw [Nat.mul_assoc 8 (q.s.dim*q.s.n)]
  omega

theorem lower_end (q : Args) : q.s.secret 0+4*q.count = q.s.secret 1 := by
  unfold Shape.secret count
  ring

theorem upper_end (q : Args) : q.s.secret 1+4*q.count ≤ q.s.bound := by
  have e : q.s.secret 1+4*q.count+8*(q.s.cells*q.s.width) = q.s.bound := by
    unfold Shape.secret count Shape.bound dim
    ring
  omega

theorem mem {e : Word.Edit} :
    e ∈ q.edits tape i ↔ (i < q.publicCount ∧ e = q.pub tape i) ∨
      (q.tower = 0 ∧ (e = q.limb tape i 0 ∨ e = q.limb tape i 1)) ∨ e = q.tmp tape i := by
  simp only [edits,first,scratch,List.mem_append,List.mem_singleton]
  split_ifs <;> simp_all [or_assoc]

theorem allowed (i : ℕ) {e : Word.Edit} (he : e ∈ q.edits tape i) :
    isWritableAllocIdx 1 e.slot = true := by
  rcases mem.mp he with ⟨_,rfl⟩|⟨_,rfl|rfl⟩|rfl <;> rfl

theorem report_le (q : Args) (tape : WordTape) (i : ℕ) : q.report tape i ≤ 1 := by
  unfold report publicFlag secretFlag
  apply max_le <;> split <;> first | exact flag_le _ | exact Nat.zero_le _

theorem Valid.exclusive (h : q.Valid) (hi : i < q.count) (hj : j < q.count)
    (l : Loc) (a : Word.touches (q.edits tape i) l) (b : Word.touches (q.edits tape j) l) : i = j := by
  obtain ⟨e,he,u,hu,rfl⟩ := a
  obtain ⟨e',he',v,hv,eq⟩ := b
  have := q.public_end
  have := q.lower_end
  have hi' := fun (h' : i < q.publicCount) => h.index_lt h'
  have hj' := fun (h' : j < q.publicCount) => h.index_lt h'
  rcases mem.mp he with ⟨x,rfl⟩|⟨_,rfl|rfl⟩|rfl <;>
    rcases mem.mp he' with ⟨y,rfl⟩|⟨_,rfl|rfl⟩|rfl <;>
    simp only [pub,limb,tmp,Loc.heap.injEq] at hu hv eq <;>
    try omega
  all_goals try have := hi' x
  all_goals try have := hj' y
  all_goals first | omega | exact h.index_inj (by omega)

theorem Valid.disjoint (h : q.Valid) (hi : i < q.count) (l : Loc)
    (a : Word.touches (q.edits tape i) l) :
    ¬ q.extra l ∧ ¬bytes 6 q.s.keyStatus 4 l := by
  obtain ⟨e,he,u,hu,rfl⟩ := a
  have := q.public_end
  have := q.lower_end
  have := q.upper_end
  rcases mem.mp he with ⟨x,rfl⟩|⟨x,rfl|rfl⟩|rfl
  all_goals try have := h.index_lt x
  all_goals
    simp only [pub,limb,tmp,extra,Word.Param,bytes,Loc.heap.injEq,keyStatus] at hu ⊢
    constructor
    · rintro (⟨_,_,h⟩|⟨_,_,eq⟩|⟨ne,j,hj,eq⟩) <;> first | contradiction | omega
    · rintro ⟨_,_,eq⟩
      omega

theorem status_free (q : Args) (l : Loc) (a : bytes 6 q.s.keyStatus 4 l) : ¬q.extra l := by
  have := q.lower_end
  have := q.upper_end
  obtain ⟨j,hj,rfl⟩ := a
  unfold keyStatus
  rintro (⟨_,_,eq⟩|⟨_,_,eq⟩|⟨_,_,_,eq⟩)
  · contradiction
  · have := (Loc.heap.inj eq).1
    omega
  · have := (Loc.heap.inj eq).2
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
