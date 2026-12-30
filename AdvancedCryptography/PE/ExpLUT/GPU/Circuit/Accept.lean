import PE.ExpLUT.GPU.Circuit.Poly

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! The accept bit ranges over every coefficient of the short part.
The same bit gates the entire assembled key, including all gadget digits. -/

namespace RingSpec
variable (d : RingSpec) {C : Context}

def within (a : d.Wire C) (s : ℕ) : Flag C :=
  ((d.lit s).lt a).inv.or (a.lt (d.lit (d.q-s))).inv

theorem within_eval {a : d.Wire C} {r : C.Input} {x : d.Scalar}
    (ha : (a.bits r).toNat = x.val) (s : ℕ) (hs : s < d.q) :
    (d.within a s).test r = true ↔ zabs x ≤ s := by
  have hg := d.upper
  rw [within,Flag.test_or,Flag.test_inv,Flag.test_inv,Word.test_lt,Word.test_lt,ha,lit,lit,
    Word.bits_constant,Word.bits_constant,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hs.trans hg),Nat.mod_eq_of_lt (by omega : d.q-s < 2^d.k),
    zabs,ZMod.valMinAbs_natAbs_eq_min]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private def every {ι : Type} (p : ι → Flag C) : List ι → Flag C
  | [] => .lit true
  | i :: is => (p i).and (every p is)

private theorem every_iff {ι : Type} (p : ι → Flag C) (r : C.Input) (l : List ι) :
    (every p l).test r = true ↔ ∀ i ∈ l, (p i).test r = true := by
  induction l with
  | nil => simp [every,Flag.lit,Flag.test,Net.eval]
  | cons i is ih => simp [every,ih]

variable {ι : Type} [Enum ι]

def accept (v : ι → d.PolyNet C) (s : ℕ) : Flag C :=
  every (fun ij : ι × Fin d.degree => d.within (v ij.1 ij.2) s) Enum.list

theorem accept_eval [Fintype ι] [DecidableEq ι]
    {v : ι → d.PolyNet C} {x : ι → d.Poly} {r : C.Input}
    (h : ∀ i, d.Encodes r (v i) (x i)) (s : ℕ) (hs : s < d.q) :
    (d.accept v s).test r = true ↔ x ∈ famBall d.q d.degree ι s := by
  rw [accept,every_iff,mem_famBall]
  constructor
  · intro ht i
    exact (cnorm_le_iff _ _).mpr fun j =>
      (d.within_eval (h i j) s hs).mp (ht (i,j) (Enum.complete _))
  · rintro ht ⟨i,j⟩ _
    exact (d.within_eval (h i j) s hs).mpr ((cnorm_le_iff _ _).mp (ht i) j)

end RingSpec

end AdvancedCryptography.ExpLUT.GPU
