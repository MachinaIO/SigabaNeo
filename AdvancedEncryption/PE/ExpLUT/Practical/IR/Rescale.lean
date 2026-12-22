import PE.ExpLUT.Practical.IR.PivotSweep

/-! Follow every root, diagonal overwrite, strict lower product and mirrored upper clear in row-major memory. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

def rootAt (x : Square) (k : Nat) := computeQ .root (x k k).re zero

def scaledAt (x : Square) (r t : Nat) : C :=
  if r < t then czero
  else if r = t then ⟨rootAt x t,zero⟩
  else times (x r t) (rootAt x t)

def scaleOne (n k : Nat) (root : Q) (r : Nat) (a : Matrix) :=
  let t := put a (k*n+r) czero
  write t (r*n+k) (times (t (r*n+k)) root)

def rescale (n k : Nat) (a : Matrix) :=
  let root := computeQ .root (a (k*n+k)).re zero
  traverse (scaleOne n k root) (n-(k+1)) (k+1)
    ⟨put a (k*n+k) ⟨root,zero⟩,true⟩

/-- Processed columns have been scaled and the corresponding strict
upper rows have been cleared. The current column is live up to cut. -/
structure Frontier (n : Nat) (x : Square) (k cut : Nat) (a : Matrix) : Prop where
  lower : ∀ r < n, ∀ t ≤ r, a (r*n+t) =
    if t < k ∨ t = k ∧ r < cut then scaledAt x r t else x r t
  upper : ∀ r < n, ∀ t, r < t → t < n → (r < k ∨ r = k ∧ t < cut) → a (r*n+t) = czero

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem scale_start (hk : k < n) (h : Frontier n x k 0 a) :
    Frontier n x k (k+1) (put a (k*n+k) ⟨rootAt x k,zero⟩) := by
  constructor
  · intro r hr t ht
    rw [get_put _ _ hk (by omega),h.lower r hr t ht]
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [scaledAt]
    next ne =>
      simp only [show (t<k ∨ t=k ∧ r<k+1) ↔ (t<k ∨ t=k ∧ r<0) by omega]
  · intro r hr t lo hi proc
    rw [get_put _ _ hk hi,ite_eq_right (by omega)]
    exact h.upper r hr t lo hi (by omega)

theorem scale_step (lo : k < i) (hi : i < n) (h : Frontier n x k i a) :
    Reaches ((scaledAt x i k).valid) (Frontier n x k (i+1))
      (scaleOne n k (rootAt x k) i a) := by
  have hk : k < n := by omega
  unfold scaleOne
  dsimp only
  rw [get_put _ _ hi hk,ite_eq_right (by omega),h.lower i hi k (by omega),ite_eq_right (by omega)]
  have scaled : times (x i k) (rootAt x k) = scaledAt x i k := by
    rw [scaledAt,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [scaled]
  refine ⟨Iff.rfl,fun _ => ⟨?_,?_⟩⟩
  · intro r hr t ht
    dsimp only [write]
    rw [get_put _ _ hk (by omega),get_put _ _ hi (by omega),ite_eq_right
      (show ¬(r=k ∧ t=i) by omega),h.lower r hr t ht]
    split
    next hit =>
      obtain ⟨rfl,rfl⟩ := hit
      exact (ite_eq_left (by omega)).symm
    next ne =>
      simp only [show (t<k ∨ t=k ∧ r<i+1) ↔ t<k ∨ t=k ∧ r<i by omega]
  · intro r hr t lt ht proc
    dsimp only [write]
    rw [get_put _ _ hk ht,ite_eq_right (by omega),get_put _ _ hi ht]
    split
    · rfl
    · exact h.upper r hr t lt ht (by omega)

def ScaleOK (n k : Nat) (x : Square) :=
  ∀ i, k < i → i < n → (scaledAt x i k).valid

theorem scale_sweep (hk : k < n) (h : Frontier n x k 0 a) :
    Reaches (ScaleOK n k x) (Frontier n x (k+1) 0) (rescale n k a) := by
  have cell : a (k*n+k) = x k k := by
    rw [h.lower k hk k (Nat.le_refl _),ite_eq_right (by omega)]
  unfold rescale
  rw [cell]
  have done := scan_from (scaleOne n k (rootAt x k)) (fun i => (scaledAt x i k).valid)
    (Frontier n x k) n (k+1) hk ⟨_,true⟩ (fun _ => scale_start hk h)
    (fun i lo hi _ state => scale_step lo hi state)
  apply done.weaken ⟨And.right,fun ok => ⟨rfl,ok⟩⟩
  intro z step
  constructor
  · intro r hr t ht
    rw [step.lower r hr t ht]
    simp only [show (t<k ∨ t=k ∧ r<n) ↔ t<k+1 ∨ t=k+1 ∧ r<0 by omega]
  · intro r hr t lt ht proc
    exact step.upper r hr t lt ht (by omega)

end ExpLUT.LDL
