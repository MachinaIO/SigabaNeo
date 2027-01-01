import SigabaNeoStd.Circuit.Unsigned.Bind
import SigabaNeoStd.Lattices.GPU.Circuit.Dwords
import SigabaNeoStd.Lattices.GPU.Circuit.Negacyclic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Products

/-!
# NAND circuits for the 1024-point NTT and transformed matrix products

The twist is shared by all ten levels. Each level binds the two halves
before the next level reads either half. All indices and twiddle factors
are public. The ports use the same 32-bit slots as the CUDA buffers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.NTT
open Cslib PtxSym Transform
open SigabaNeo.Fixed.Unsigned (Word U64 Context)

variable {C : Context} {p n : ℕ} {r : C.Input}
variable {a b : U64 C} {x y : ZMod p}

/-- A canonical residue on a widened arithmetic wire. -/
def Holds (r : C.Input) (a : U64 C) (x : ZMod p) := a.value r = UInt64.ofNat x.val

theorem constant (r : C.Input) (x : ZMod p) : Holds r (.lit (UInt64.ofNat x.val)) x :=
  Word.value_lit _ _

variable [Fact p.Prime] (t : Table p)

include t in
theorem plus (ha : Holds r a x) (hb : Holds r b y) :
    Holds r (Rns.addMod (UInt64.ofNat p) a b) (x+y) := by
  unfold Holds at *
  rw [Rns.addMod_value, ha, hb, ZMod.val_add]
  exact modAddWord_eq (by have := t.small; omega) x.val_lt y.val_lt

include t in
theorem minus (ha : Holds r a x) (hb : Holds r b y) :
    Holds r (Rns.subMod (UInt64.ofNat p) a b) (x-y) := by
  unfold Holds at *
  rw [Rns.subMod_value, ha, hb, ← Rns.val_sub_mod]
  exact modSubWord_eq (by have := t.small; omega) x.val_lt y.val_lt

include t in
theorem times (ha : Holds r a x) (hb : Holds r b y) :
    Holds r (Rns.mulMod (modNormParams p) a b) (x*y) := by
  unfold Holds at *
  rw [Rns.mulMod_value, ha, hb, ZMod.val_mul]
  exact mulRemWord64_eq_mod t.valid (by have := t.small; omega) x.val_lt y.val_lt

def packed (n : ℕ) (x : ℕ → ZMod p) : BitVec (32*n) :=
  packed32 n (fun i ↦ UInt64.ofNat (x i).val)

omit [Fact p.Prime] in
theorem store {v : Wires C} {z : ℕ → ZMod p} (h : ∀ i < n, Holds r (v i) (z i)) :
    (collect32 v n).bits r = packed n z :=
  (packed32_eq h).symm

include t in
theorem load {v : Word C (32*n)} {z : ℕ → ZMod p}
    (h : v.bits r = packed n z) (i : ℕ) (hi : i < n) :
    Holds r (readDword v i) (z i) := by
  rw [Holds, value_readDword, h, packed, word32_packed _ _ hi]
  exact low32_ofNat ((z i).val_lt.trans (t.small.trans (by decide)))

/-- The two children share the inputs of each butterfly. Joining them
uses only static wiring. -/
def levels (p : ℕ) : (k : ℕ) → ZMod p → {C : Context} → Wires C → Word C (32*2^k)
  | 0, _, _, v => collect32 v 1
  | k+1, ω, _, v =>
    let m := 2^k
    let lower := collect32 (fun i ↦ Rns.addMod (UInt64.ofNat p) (v i) (v (m+i))) m
    let upper := collect32 (fun i ↦ Rns.mulMod (modNormParams p)
      (Rns.subMod (UInt64.ofNat p) (v i) (v (m+i))) (.lit (UInt64.ofNat (ω^i).val))) m
    lower.share upper fun a b ↦
      (levels p k (ω^2) (readDword a)).share (levels p k (ω^2) (readDword b)) fun l u ↦
        collect32 (fun j ↦ if j < m then readDword l j else readDword u (j-m)) (2^(k+1))

include t in
theorem levels_eq (k : ℕ) (ω : ZMod p) (v : Wires C) (z : ℕ → ZMod p)
    (h : ∀ i < 2^k, Holds r (v i) (z i)) :
    (levels p k ω v).bits r = packed (2^k) (dif k ω z) := by
  induction k generalizing C r ω v z with
  | zero =>
    rw [levels]
    apply store
    intro i hi
    rw [show i = 0 by omega, dif]
    exact h _ (by decide)
  | succ k ih =>
    rw [levels]
    rw [pow_succ' 2 k] at h
    apply Word.share_eq
    intro D s a b ha hb
    let l := fun i ↦ z i + z (2^k+i)
    let u := fun i ↦ (z i - z (2^k+i)) * ω^i
    have hl : a.bits s = packed (2^k) l := ha.trans (store fun i hi ↦
      plus t (h i (by omega)) (h _ (by omega)))
    have hu : b.bits s = packed (2^k) u := hb.trans (store fun i hi ↦
      times t (minus t (h i (by omega)) (h _ (by omega))) (constant _ _))
    apply Word.share_eq
    intro D' s' a' b' ha' hb'
    have ll := ha'.trans (ih (ω^2) _ l (load t hl))
    have uu := hb'.trans (ih (ω^2) _ u (load t hu))
    apply store
    intro i hi
    rw [pow_succ' 2 k] at hi
    rw [dif]
    split
    · exact load t ll _ (by omega)
    · exact load t uu _ (by omega)

abbrev Tile (C : Context) := Word C (32*1024)

def transform (t : Table p) (v : Fin 1024 → U64 C) : Tile C :=
  let ψ : ZMod p := t.base
  let twist := collect32 (fun i ↦ Rns.mulMod (modNormParams p)
    (.lit (UInt64.ofNat (ψ^i).val)) (v (Fin.ofNat 1024 i))) 1024
  twist.share (.constant 0 0) fun a _ ↦ levels p 10 (ψ^2) (readDword a)

def tile (t : Table p) (x : Negacyclic (ZMod p) 1024) :=
  packed 1024 (fun j ↦ t.transform x (Fin.ofNat 1024 j))

theorem transform_eq {v : Fin 1024 → U64 C} {f : Negacyclic (ZMod p) 1024}
    (h : ∀ i, Holds r (v i) (f.coeffs i)) :
    (transform t v).bits r = tile t f := by
  let ψ : ZMod p := t.base
  let z := fun i ↦ ψ^i * f.coeffs (Fin.ofNat 1024 i)
  unfold transform
  apply Word.share_eq
  intro D s a _ ha _
  have hx : a.bits s = packed 1024 z :=
    ha.trans (store fun i _ ↦ times t (constant _ _) (h _))
  rw [levels_eq t 10 (ψ^2) _ z (load t hx)]
  apply SigabaNeo.Fixed.Unsigned.block_ext
  intro i hi
  have hj : i < 1024 := hi
  rw [tile, packed, packed, packed32, packed32, SigabaNeo.Fixed.Unsigned.blockAt_pack _ _ hi,
    SigabaNeo.Fixed.Unsigned.blockAt_pack _ _ hj, t.transform_eq, NTT.forward,
    Fin.val_ofNat, Nat.mod_eq_of_lt hj]
  rfl

/-- A linear-size accumulator over a public number of columns. -/
def dot (p : ℕ) : (m : ℕ) → (Fin m → U64 C) → (Fin m → U64 C) → U64 C
  | 0, _, _ => .lit 0
  | m+1, a, b => Rns.addMod (UInt64.ofNat p)
      (Rns.mulMod (modNormParams p) (a 0) (b 0)) (dot p m (Fin.tail a) (Fin.tail b))

include t in
theorem dot_eq {a b : Fin n → U64 C} {x y : Fin n → ZMod p}
    (hx : ∀ i, Holds r (a i) (x i)) (hy : ∀ i, Holds r (b i) (y i)) :
    Holds r (dot p n a b) (∑ i, x i * y i) := by
  induction n with
  | zero => simp [dot, Holds]
  | succ n ih =>
    rw [dot, Fin.sum_univ_succ]
    exact plus t (times t (hx 0) (hy 0)) (ih (fun i ↦ hx i.succ) (fun i ↦ hy i.succ))

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
