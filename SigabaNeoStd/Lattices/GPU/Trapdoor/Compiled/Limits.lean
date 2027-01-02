import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Launch

/-! Dimensions of a native launch. PTX forbids zero extents, and grid.x has
a different limit from grid.y and grid.z. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Launch

variable {κ : Type}

/-- No empty or oversized blocks, including the partial last row of a grid. -/
def Grid (g : ℕ × ℕ × ℕ) : Prop :=
  (0 < g.1 ∧ g.1 < 2^31) ∧ (0 < g.2.1 ∧ g.2.1 ≤ 65535) ∧ (0 < g.2.2 ∧ g.2.2 ≤ 65535)

def Block (b : ℕ × ℕ × ℕ) : Prop :=
  (0 < b.1 ∧ b.1 ≤ 1024) ∧ (0 < b.2.1 ∧ b.2.1 ≤ 1024) ∧ (0 < b.2.2 ∧ b.2.2 ≤ 64) ∧
    Lachesis.PTX.vol b ≤ 1024

def Args (sizes : List ℕ) (args : List ℕ) : Prop := List.Forall₂ (fun w v => v < 256^w) sizes args

@[simp] theorem args_cons {w v : ℕ} {ws vs : List ℕ} :
    Args (w::ws) (v::vs) ↔ v < 256^w ∧ Args ws vs := List.forall₂_cons

@[simp] theorem args_nil : Args [] [] := .nil

structure Fits (sizes : κ → List ℕ) (j : Launch κ) : Prop where
  grid : Grid j.grid
  block : Block j.block
  args : Args (sizes j.op) j.args
  dyn : j.dyn ≤ 32768

theorem linearGrid_ok {n : ℕ} (h : 0 < n ∧ n < 2^61) : Grid (linearGrid n 256) := by
  let k := (n+256-1)/256
  let x := min k (2^31-1)
  let rows := (k+x-1)/x
  let y := min rows 65535
  have hk : 0 < k ∧ k ≤ 2^53 := by unfold k; omega
  have hx : 0 < x ∧ x < 2^31 := by unfold x; omega
  have hr : 0 < rows ∧ rows ≤ 2^23 := by
    refine ⟨Nat.div_pos (by omega) hx.1,(Nat.div_le_iff_le_mul hx.1).mpr ?_⟩
    unfold x
    omega
  have hy : 0 < y ∧ y ≤ 65535 := by unfold y; omega
  refine ⟨hx,hy,Nat.div_pos (by change y ≤ rows+y-1; omega) hy.1,
    (Nat.div_le_iff_le_mul hy.1).mpr ?_⟩
  change rows+y-1 ≤ 65535*y+y-1
  unfold y
  omega

/-- All and only the coordinates below the logical length are active.
The linear index is 64-bit even when the grid spills into y and z. -/
theorem linearGrid_covers {n : ℕ} (h : 0 < n ∧ n < 2^61) :
    n ≤ Lachesis.PTX.vol (linearGrid n 256)*256 ∧
    Lachesis.PTX.vol (linearGrid n 256)*256 < 2^64 := by
  let k := (n+256-1)/256
  let x := min k (2^31-1)
  let r := (k+x-1)/x
  let y := min r 65535
  let z := (r+y-1)/y
  have ok := linearGrid_ok h
  obtain ⟨⟨hx,_⟩,⟨hy,_⟩,_⟩ : (0 < x ∧ x < 2^31) ∧ (0 < y ∧ y ≤ 65535) ∧ 0 < z ∧ z ≤ 65535 := ok
  have hk : 0 < k ∧ k ≤ 2^53 := by unfold k; omega
  have hr : k ≤ x*r ∧ x*r < k+x := by
    have hm := Nat.div_add_mod (k+x-1) x
    have := Nat.mod_lt (k+x-1) hx
    unfold r
    omega
  have hz : r ≤ y*z ∧ y*z < r+y := by
    have hm := Nat.div_add_mod (r+y-1) y
    have := Nat.mod_lt (r+y-1) hy
    unfold z
    omega
  have low := Nat.mul_le_mul_left x hz.1
  have high := Nat.mul_le_mul_left x hz.2.le
  rw [Nat.mul_add] at high
  have xy : x*y ≤ (2^31-1)*65535 := Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)
  have le : n ≤ k*256 := by unfold k; omega
  change n ≤ x*y*z*256 ∧ x*y*z*256 < 2^64
  rw [Nat.mul_assoc x y z]
  omega

theorem chunks_all {f : ℕ → ℕ → Launch κ} {p : Launch κ → Prop} {n : ℕ}
    (ok : ∀ start len, start+len ≤ n → 0 < len → len ≤ 65535 → p (f start len)) :
    ∀ j ∈ chunks n f, p j := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have h := chunk_bounds (List.mem_range.mp hi)
  exact ok _ _ h.2 h.1 (min_le_left _ _)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Launch
