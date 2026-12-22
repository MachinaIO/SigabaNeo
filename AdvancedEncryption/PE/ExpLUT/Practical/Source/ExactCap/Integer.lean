import PE.ExpLUT.Practical.Source.ExactCap.Powers

/-! A finite decision procedure with cached Q64.64 root pairs and unbounded integer dot products. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

abbrev Word := ℤ × ℤ

def project (x : Pair) : Word := (⌊x.1*2^64⌋,⌊x.2*2^64⌋)
def scale (x : Word) (z : ℤ) : Word := (x.1*z,x.2*z)
def convert (x : Word) : Pair := (x.1/2^64,x.2/2^64)

theorem convert_sum {ι : Type} [Fintype ι] (u : ι → Word) :
    convert (∑ i, u i) = ∑ i, convert (u i) := by
  ext <;> simp only [convert,Prod.fst_sum,Prod.snd_sum,Int.cast_sum,Finset.sum_div]

theorem convert_scale (w : Pair) (j i : Fin n) (z : ℤ) :
    convert (scale (project (root (table w n) j i)) z) =
      (qtr ((qr w n j i).1*z),qtr ((qr w n j i).2*z)) := by
  rw [root_at]
  have h : onGrid (qr w n j i).1 ∧ onGrid (qr w n j i).2 := quadrant (lattice _ _) _
  rw [scaled h.1,scaled h.2]
  rfl

def words (w : Pair) (n : ℕ) := (table w n).map project

def position (j i : Fin n) : Fin (2*n) :=
  ⟨((2*j.val+1)*i.val)%(2*n),Nat.mod_lt _ (Nat.mul_pos (by decide)
    (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩

def transform (R : Vector Word (2*n)) (y : Fin n → ℤ) (j : Fin n) :=
  ∑ i : Fin n, scale R[(position j i).val] (y i)

def entries (R : Vector Word (2*n)) (T : Raw n a k) (j : Fin n) : Rect k a :=
  fun h l => convert (transform R (T l h) j)

theorem entries_eq (w : Pair) (T : Raw n a k) (j : Fin n) :
    entries (words w n) T j = qview w T j := by
  funext h l
  rw [entries,transform,convert_sum,qview]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [words,Vector.getElem_map]
  exact convert_scale w j i _

def test (w : Pair) (s : ℚ) (T : Raw n a k) : Bool :=
  let R := words w n
  decide (∀ j : Fin n, frequency s (entries R T j) = true)

theorem test_eq (w : Pair) (s : ℚ) (T : Raw n a k) :
    test w s T = accepts w s T := by
  simp only [test,accepts,entries_eq]

theorem test_iff {P : Profile p} {d : ℕ} {w : Pair} (hw : incl w = primitive d)
    (hr : P.roots = quantizedRoots p d) (hf : bits P = 64) (s : ℚ) (T : Trap p) :
    test w s (centered T) = true ↔ Admitted P T (s:ℝ) := by
  rw [test_eq,accepts_iff hw hr hf]

#print axioms entries_eq
#print axioms test_iff

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
