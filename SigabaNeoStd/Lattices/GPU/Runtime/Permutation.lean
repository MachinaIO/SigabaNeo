import SigabaNeoStd.Lattices.GPU.Runtime.Signed

namespace SigabaNeo.Lattices.GPU.Runtime.Coord
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

/-! Output permutations. Compose a permutation of the polynomials with
one of the coefficients. The CRT tower index is preserved. -/
open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)

variable {i j n m : ℕ} {f g : ℕ → ℕ}

theorem packedDiv (i : ℕ) (hj : j < m) : (i*m+j)/m = i := by
  rw [Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero]

theorem packedMod (i : ℕ) (hj : j < m) : (i*m+j)%m = j := Nat.mul_add_mod_of_lt hj

structure Iso (n : ℕ) (f g : ℕ → ℕ) : Prop where
  bound : ∀ i < n, f i < n
  undo : ∀ i < n, g (f i) = i

theorem Iso.injective (h : Iso n f g) (hi : i < n) (hj : j < n) (e : f i = f j) :
    i = j := (h.undo i hi).symm.trans ((congrArg g e).trans (h.undo j hj))

theorem Iso.surjective (h : Iso n f g) (i : ℕ) (hi : i < n) :
    ∃ j < n, g j = i := ⟨f i,h.bound _ hi,h.undo i hi⟩

theorem refl (n : ℕ) : Iso n id id := ⟨fun _ hi => hi,fun _ _ => rfl⟩

def combine (m : ℕ) (f a : ℕ → ℕ) (i : ℕ) := f (i/m)*m+a (i%m)

theorem Iso.combine {a b : ℕ → ℕ} (h : Iso n f g) (k : Iso m a b) (hm : 0 < m) :
    Iso (n*m) (combine m f a) (combine m g b) := by
  constructor
  · intro i hi
    exact pack (h.bound _ (unpack hi hm)) (k.bound _ (Nat.mod_lt _ hm))
  · intro i hi
    have r := k.bound _ (Nat.mod_lt i hm)
    rw [Coord.combine,Coord.combine,packedDiv _ r,packedMod _ r,
      h.undo _ (unpack hi hm),k.undo _ (Nat.mod_lt _ hm),Nat.div_add_mod']

def swap (n m i : ℕ) := i%m*n+i/m

theorem swap_iso (n : ℕ) (hm : 0 < m) : Iso (n*m) (swap n m) (swap m n) := by
  constructor
  · intro i hi
    rw [Nat.mul_comm]
    exact pack (Nat.mod_lt _ hm) (unpack hi hm)
  · intro i hi
    have b := unpack hi hm
    rw [swap,swap,packedMod _ b,packedDiv _ b,Nat.div_add_mod']

def twist (adj eval : Bool) (n j : ℕ) :=
  if adj then if eval then n-1-j else if j = 0 then 0 else n-j else j

theorem twist_iso (adj eval : Bool) (n : ℕ) : Iso n (twist adj eval n) (twist adj eval n) := by
  constructor <;> intro i hi <;> unfold twist <;> split_ifs <;> omega

def transposed (s : Shape) (adj eval : Bool) (i : ℕ) :=
  combine s.stride (swap s.rows s.cols) (combine s.degree id (twist adj eval s.degree)) i

def original (s : Shape) (adj eval : Bool) (i : ℕ) :=
  combine s.stride (swap s.cols s.rows) (combine s.degree id (twist adj eval s.degree)) i

variable {s : Shape}
theorem forward (h : s.Valid) (adj eval : Bool) :
    Iso s.count (transposed s adj eval) (original s adj eval) := by
  have k := (refl s.limbs).combine (twist_iso adj eval s.degree) h.degree
  rw [Nat.mul_comm s.limbs] at k
  exact (swap_iso s.rows h.cols).combine k h.stride

theorem backward (h : s.Valid) (adj eval : Bool) :
    Iso s.count (original s adj eval) (transposed s adj eval) := by
  have k := (refl s.limbs).combine (twist_iso adj eval s.degree) h.degree
  have b := swap_iso s.cols h.rows
  rw [Nat.mul_comm s.limbs] at k
  rw [Nat.mul_comm s.cols] at b
  exact b.combine k h.stride

theorem transposed_eq (s : Shape) (adj eval : Bool) (i : ℕ) :
    transposed s adj eval i =
      swap s.rows s.cols (i/s.stride)*s.stride +
      (i%s.stride-i%s.degree) + twist adj eval s.degree (i%s.degree) := by
  have eq := Nat.mod_mod_of_dvd i (show s.degree ∣ s.stride from ⟨s.limbs,rfl⟩)
  have b := Nat.div_add_mod' (i%s.stride) s.degree
  rw [eq] at b
  simp only [transposed,combine,id_eq,eq]
  omega

/-- The stored offset of the tower after removing the coefficient position. -/
def towerOffset (i stride j : ℕ) :=
  let r := residual i stride (inverse stride)
  plus (minus r j) (IntOp.choose 0 (neg64 stride) (IntOp.ltU 64 r stride))

theorem tower_eq (hi : i < B) (hm : 0 < m) (mb : m < B) (hj : j ≤ i%m) :
    towerOffset i m j = i%m-j := by
  have r : residual i m (inverse m) < B := by rw [residual_eq hi hm];omega
  have b := Nat.mod_lt i hm
  have z := remAdd_eq hi hm mb
  rw [remAdd,plus_eq] at z
  rw [towerOffset,plus_eq,minus_eq _ j (by unfold base;omega),Nat.mod_add_mod]
  unfold base at *
  omega

theorem reverse_eq (hj : j < n) (hb : n < B) :
    plus n (AluOp.apply (.not 64) [j]) = n-1-j := by
  change plus n (B-1-j%B) = _
  rw [plus_eq,Nat.mod_eq_of_lt (hj.trans hb)]
  unfold base;omega

end SigabaNeo.Lattices.GPU.Runtime.Coord
