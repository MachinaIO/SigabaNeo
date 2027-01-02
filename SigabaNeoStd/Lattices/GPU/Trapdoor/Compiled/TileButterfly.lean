import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileGroup

/-! # Register results of the two decimation orders -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


local notation "L" => (2^32 : ℕ)

def butterflyOp (d : Job) (n : ℕ) (inv : Bool) (j x y : ℕ) :=
  let p := d.p%L
  let f := factor d.toRow n (2*j)
  let w := root d.toRow (2*j)
  if inv then
    let z := single 32 y w f p
    (sumOp p x z,revOp p x z)
  else
    (sumOp p x y,mulOp (diffOp p x y) w f p)

theorem butterfly_eq (κ : Bool) (d : Job) {n x y : ℕ}
    (hx : x < L) (hy : y < L) (hf : factor d.toRow n (2*j) < L) :
    butterflyOp d n κ j x y = combine d.toRow n κ j x y := by
  cases κ
  · simp only [butterflyOp,combine,Bool.false_eq_true,ite_false]
    rw [diff_eq hx hy,sum_eq (res_lt _),mul_eq (minus_lt ..) hf (res_lt _)]
    rfl
  · simp only [butterflyOp,combine,ite_true]
    rw [single_eq hy hf (res_lt _),sum_eq (res_lt _),
      rev_eq hx (show Transform.shoupWord L L (d.p%L) y (root d.toRow (2*j))
        (factor d.toRow n (2*j)) < L from res_lt _)]
    rfl

theorem butterfly_lt (d : Job) (n : ℕ) (κ : Bool) (j x y : ℕ) :
    (combine d.toRow n κ j x y).1 < L ∧ (combine d.toRow n κ j x y).2 < L := by
  cases κ <;> exact ⟨res_lt _,res_lt _⟩

theorem twoResults (d : Job) (κ : Bool) (hv : Small v) (g : ℕ)
    (hf : factor d.toRow b.n (2*twiddle b.n.log2 (s+1) (slot s 2 g 0)) < L) :
    let i := slot s 2 g
    let z := butterflyOp d b.n κ (twiddle b.n.log2 (s+1) (i 0)) (v (i 0)) (v (i 1))
    let f := Tile.pass d.toRow b.n κ s 1 v
    z.1 = f (i 0) ∧ z.2 = f (i 1) := by
  dsimp only
  rw [butterfly_eq _ _ (hv _) (hv _) hf,pass_two _ _ _ _ _ _ (by decide : 0 < 2),
    pass_two _ _ _ _ _ _ (by decide : 1 < 2)]
  exact ⟨rfl,rfl⟩

theorem F.fourResults (d : Job) (hv : Small v) (g : ℕ)
    (h0 : factor d.toRow b.n (2*twiddle b.n.log2 (s+2) (slot s 4 g 0)) < L)
    (h1 : factor d.toRow b.n (2*twiddle b.n.log2 (s+2) (slot s 4 g 1)) < L)
    (h2 : factor d.toRow b.n (2*twiddle b.n.log2 (s+1) (slot s 4 g 0)) < L)
    (h3 : factor d.toRow b.n (2*twiddle b.n.log2 (s+1) (slot s 4 g 2)) < L) :
    let i := slot s 4 g
    let f := fun j a => butterflyOp d b.n false (twiddle b.n.log2 (s+j) (i a))
    let u := f 2 0 (v (i 0)) (v (i 2))
    let w := f 2 1 (v (i 1)) (v (i 3))
    let x := f 1 0 u.1 w.1
    let y := f 1 2 u.2 w.2
    let z := Tile.pass d.toRow b.n false s 2 v
    x.1 = z (i 0) ∧ x.2 = z (i 1) ∧ y.1 = z (i 2) ∧ y.2 = z (i 3) := by
  dsimp only
  have a := butterfly_lt d b.n false (twiddle b.n.log2 (s+2) (slot s 4 g 0))
    (v (slot s 4 g 0)) (v (slot s 4 g 2))
  have c := butterfly_lt d b.n false (twiddle b.n.log2 (s+2) (slot s 4 g 1))
    (v (slot s 4 g 1)) (v (slot s 4 g 3))
  have e₀ := butterfly_eq false d (hv (slot s 4 g 0)) (hv (slot s 4 g 2)) h0
  have e₁ := butterfly_eq false d (hv (slot s 4 g 1)) (hv (slot s 4 g 3)) h1
  have e₂ := butterfly_eq false d a.1 c.1 h2
  have e₃ := butterfly_eq false d a.2 c.2 h3
  simp only [e₀,e₁,e₂,e₃,pass_four _ _ _ _ _ _ (by decide : 0 < 4),
    pass_four _ _ _ _ _ _ (by decide : 1 < 4),pass_four _ _ _ _ _ _ (by decide : 2 < 4),
    pass_four _ _ _ _ _ _ (by decide : 3 < 4),four,ite_true,Bool.false_eq_true,
    ite_false,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
    show (3:ℕ) ≠ 2 by decide,and_self]

theorem I.fourResults (d : Job) (hv : Small v) (g : ℕ)
    (h0 : factor d.toRow b.n (2*twiddle b.n.log2 (s+1) (slot s 4 g 0)) < L)
    (h1 : factor d.toRow b.n (2*twiddle b.n.log2 (s+1) (slot s 4 g 2)) < L)
    (h2 : factor d.toRow b.n (2*twiddle b.n.log2 (s+2) (slot s 4 g 0)) < L)
    (h3 : factor d.toRow b.n (2*twiddle b.n.log2 (s+2) (slot s 4 g 1)) < L) :
    let i := slot s 4 g
    let f := fun j a => butterflyOp d b.n true (twiddle b.n.log2 (s+j) (i a))
    let u := f 1 0 (v (i 0)) (v (i 1))
    let w := f 1 2 (v (i 2)) (v (i 3))
    let x := f 2 0 u.1 w.1
    let y := f 2 1 u.2 w.2
    let z := Tile.pass d.toRow b.n true s 2 v
    x.1 = z (i 0) ∧ y.1 = z (i 1) ∧ x.2 = z (i 2) ∧ y.2 = z (i 3) := by
  dsimp only
  have a := butterfly_lt d b.n true (twiddle b.n.log2 (s+1) (slot s 4 g 0))
    (v (slot s 4 g 0)) (v (slot s 4 g 1))
  have c := butterfly_lt d b.n true (twiddle b.n.log2 (s+1) (slot s 4 g 2))
    (v (slot s 4 g 2)) (v (slot s 4 g 3))
  have e₀ := butterfly_eq true d (hv (slot s 4 g 0)) (hv (slot s 4 g 1)) h0
  have e₁ := butterfly_eq true d (hv (slot s 4 g 2)) (hv (slot s 4 g 3)) h1
  have e₂ := butterfly_eq true d a.1 c.1 h2
  have e₃ := butterfly_eq true d a.2 c.2 h3
  simp only [e₀,e₁,e₂,e₃,pass_four _ _ _ _ _ _ (by decide : 0 < 4),
    pass_four _ _ _ _ _ _ (by decide : 1 < 4),pass_four _ _ _ _ _ _ (by decide : 2 < 4),
    pass_four _ _ _ _ _ _ (by decide : 3 < 4),four,ite_true,
    ite_false,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
    show (3:ℕ) ≠ 2 by decide,and_self]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
