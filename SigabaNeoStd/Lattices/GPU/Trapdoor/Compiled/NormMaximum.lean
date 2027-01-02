import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormResult

/-! # The largest block result attains both atomic maxima -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def rowValue (v : ℕ → ℕ → ℤ) (c : ℕ) := saturate (Reduction.block (v c))

def contribution (s : Shape) (v : ℕ → ℕ → ℤ) (t : Lanes s) : ℕ × ℕ :=
  let r := rowValue v t.1
  if t.2.val = 0 then (r,flag s r) else (0,0)

def largest (s : Shape) (v : ℕ → ℕ → ℤ) := (Finset.range (size s)).sup (rowValue v)

def cap (s : Shape) (v : ℕ → ℕ → ℤ) (seed : ℕ × ℕ) :=
  seed ⊔ (largest s v,flag s (largest s v))

variable {s : Shape} {v : ℕ → ℕ → ℤ} {seed : ℕ × ℕ}

theorem size_pos (h : s.Valid) : 0 < size s := by
  have := h.width_le
  have pos := h.cells_range.1
  unfold Shape.cells at pos
  unfold size
  have := Nat.pos_of_mul_pos_right pos
  omega

theorem attained (h : s.Valid) (v : ℕ → ℕ → ℤ) :
    ∃ c : Fin (size s), largest s v = rowValue v c := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup (Finset.range (size s))
    ⟨0,Finset.mem_range.mpr (size_pos h)⟩ (rowValue v)
  exact ⟨⟨i,Finset.mem_range.mp hi⟩,e⟩

theorem exactMax (h : s.Valid) : ∃ t, seed ⊔ contribution s v t = cap s v seed := by
  obtain ⟨c,e⟩ := attained h v
  refine ⟨(c,0),?_⟩
  rw [cap,e]
  rfl

theorem flag_le (s : Shape) {x y : ℕ} (e : x ≤ y) : flag s x ≤ flag s y := by
  simp only [flag,permitted,decide_eq_true_eq]
  split_ifs <;> omega

theorem below (t : Lanes s) : contribution s v t ≤ cap s v seed := by
  have h : rowValue v t.1 ≤ largest s v :=
    Finset.le_sup (f:=rowValue v) (Finset.mem_range.mpr t.1.isLt)
  refine le_trans ?_ le_sup_right
  dsimp only [contribution]
  split
  · exact ⟨h,flag_le s h⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem cap_lt (h : s.Valid) (v : ℕ → ℕ → ℤ) (a : seed.1 < 2^64) (b : seed.2 < 2^32) :
    (cap s v seed).1 < 2^64 ∧ (cap s v seed).2 < 2^32 := by
  obtain ⟨c,e⟩ := attained h v
  rw [cap,e]
  exact ⟨max_lt a (saturate_lt _),max_lt b (flag_lt _ _)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
