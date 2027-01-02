import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Tile.Index

/-! # Fused radix-two and radix-four passes on the compact limbs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Tile

set_option maxHeartbeats 1700000


local notation "L" => (2^32 : ℕ)

/-- All three operations retain the wrapping behavior of the word, even
when reading a noncanonical coefficient from a supplied key. -/
def sum32 (p a b : ℕ) :=
  let t := (b+a)%L
  (if p ≤ t then t-p else t)%L

def sub32 (p a b : ℕ) := ((if a < b then p else 0) + (a+L-b)%L)%L

def root (d : Row) (i : ℕ) := d.roots i % L
def factor (d : Row) (n i : ℕ) := d.roots (n+i)/L
def times32 (d : Row) (n a i : ℕ) :=
  shoupWord L L (d.p%L) a (root d i) (factor d n i)
def scaled (d : Row) (n a : ℕ) :=
  shoupWord L L (d.p%L) a (root d (2*n)) (d.roots (2*n+1)/L)

def initialRow (d : Row) (n : ℕ) (inv : Bool) (i : ℕ) :=
  if inv then d.src i % L else times32 d n (d.src i) i

def finalRow (d : Row) (n : ℕ) (inv : Bool) (v : ℕ → ℕ) (i : ℕ) :=
  if inv then times32 d n (scaled d n (v i)) i else v i

def combine (d : Row) (n : ℕ) (inv : Bool) (j a b : ℕ) :=
  let p := d.p%L
  if inv then
    let z := times32 d n b (2*j)
    (sum32 p a z, sub32 p a z)
  else
    (sum32 p a b, times32 d n (sub32 p a b) (2*j))

def two (d : Row) (n : ℕ) (inv : Bool) (s : ℕ) (v : ℕ → ℕ) (g k : ℕ) :=
  let i := slot s 2 g
  let z := combine d n inv (twiddle n.log2 (s+1) (i 0)) (v (i 0)) (v (i 1))
  if k = 0 then z.1 else z.2

def four (d : Row) (n : ℕ) (inv : Bool) (s : ℕ) (v : ℕ → ℕ) (g k : ℕ) :=
  let i := slot s 4 g
  let f := fun j a => combine d n inv (twiddle n.log2 (s+j) (i a))
  if inv then
    let u := f 1 0 (v (i 0)) (v (i 1))
    let w := f 1 2 (v (i 2)) (v (i 3))
    let x := f 2 0 u.1 w.1
    let y := f 2 1 u.2 w.2
    if k = 0 then x.1 else if k = 1 then y.1 else if k = 2 then x.2 else y.2
  else
    let u := f 2 0 (v (i 0)) (v (i 2))
    let w := f 2 1 (v (i 1)) (v (i 3))
    let x := f 1 0 u.1 w.1
    let y := f 1 2 u.2 w.2
    if k = 0 then x.1 else if k = 1 then x.2 else if k = 2 then y.1 else y.2

def pass (d : Row) (n : ℕ) (inv : Bool) (s j : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  if j = 1 then two d n inv s v (owner s 2 i) (rankIn s 2 i)
  else four d n inv s v (owner s 4 i) (rankIn s 4 i)

/-- An odd number of levels puts a radix-two pass at the large-stride end. -/
def bits (inv : Bool) (r : ℕ) :=
  if inv then if r = 1 then 1 else 2
  else if r%2 = 1 then 1 else 2

def shift (l : ℕ) (inv : Bool) (r : ℕ) :=
  if inv then l-r else r-bits inv r

def warpLocal (l : ℕ) (inv : Bool) (r : ℕ) :=
  decide (bits inv r = 2 ∧ shift l inv r < 6)

variable {n l r s k : ℕ} {inv : Bool}

theorem bits_ok (inv : Bool) (hr : 0 < r) :
    (bits inv r = 1 ∨ bits inv r = 2) ∧ bits inv r ≤ r := by
  unfold bits
  split_ifs <;> omega

theorem shift_ok (inv : Bool) (hr : 0 < r) (hl : r ≤ l) :
    shift l inv r + bits inv r ≤ l := by
  have := bits_ok inv hr
  unfold shift
  split <;> omega

def run (d : Row) (n : ℕ) (inv : Bool) (r : ℕ) (v : ℕ → ℕ) : ℕ → ℕ :=
  if _h : r = 0 then finalRow d n inv v else
    let j := bits inv r
    run d n inv (r-j) (pass d n inv (shift n.log2 inv r) j v)
termination_by r
decreasing_by have := bits_ok inv (show 0 < r by omega); omega

def result (d : Row) (n : ℕ) (inv : Bool) :=
  run d n inv n.log2 (initialRow d n inv)

theorem pass_two (d : Row) (n : ℕ) (inv : Bool) (s : ℕ) (v : ℕ → ℕ) (g : ℕ) (hk : k < 2) :
    pass d n inv s 1 v (slot s 2 g k) = two d n inv s v g k := by
  rw [pass,ite_eq_left rfl,owner_slot hk,rank_slot hk]

theorem pass_four (d : Row) (n : ℕ) (inv : Bool) (s : ℕ) (v : ℕ → ℕ) (g : ℕ) (hk : k < 4) :
    pass d n inv s 2 v (slot s 4 g k) = four d n inv s v g k := by
  rw [pass,ite_eq_right (by decide),owner_slot hk,rank_slot hk]

def Small (v : ℕ → ℕ) := ∀ i, v i < L

theorem initial_small (d : Row) (n : ℕ) (inv : Bool) : Small (initialRow d n inv) := by
  intro i
  cases inv <;> exact Nat.mod_lt _ (by decide : 0 < L)

theorem pass_small (d : Row) (n : ℕ) (inv : Bool) (s j : ℕ) (v : ℕ → ℕ) :
    Small (pass d n inv s j v) := by
  intro i
  dsimp only [pass,two,four]
  cases inv <;> split_ifs <;> exact Nat.mod_lt _ (by decide : 0 < L)

theorem run_small (d : Row) (n : ℕ) (inv : Bool) (r : ℕ) (v : ℕ → ℕ) (h : Small v) :
    Small (run d n inv r v) := by
  induction r using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    rw [run]
    split
    · intro i
      cases inv
      · exact h i
      · exact Nat.mod_lt _ (by decide : 0 < L)
    · have := bits_ok inv (show 0 < r by omega)
      exact ih _ (by omega) _ (pass_small _ _ _ _ _ _)

theorem result_small (d : Row) (n : ℕ) (inv : Bool) : Small (result d n inv) :=
  run_small _ _ _ _ _ (initial_small _ _ _)

end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Tile
