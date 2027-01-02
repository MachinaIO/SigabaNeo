import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionProduct

/-! # Upper endpoints of the fixed-point comparison -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 5600000


namespace Endpoints

set_option exponentiation.threshold 512

def upper (x y : ℕ) := (x+y+256)%2^256

def input (m : Mode) (x i : ℕ) := m.atSite (Fixed.word x i) (extend (Fixed.word x i))

def add (m : Mode) (x y : ℕ) : ℕ → ℕ
  | 0 => ((input m x 0+extend (Fixed.word y 0))%2^64+256)%2^64
  | k+1 => ((Product.up (add m x y k)+input m x (k+1))%2^64+extend (Fixed.word y (k+1)))%2^64

def top (m : Mode) (x y z : ℕ) :=
  (Fixed.word y 7 + (z+IntOp.narrow (Product.up (add m x y 6)))%2^32)%2^32

theorem input_eq (m : Mode) (x i : ℕ) : input m x i = Fixed.word x i := by
  cases m <;> simp [input,Mode.atSite,extend_eq (Fixed.word_lt _ _)]

def addNat (x y k : ℕ) : ℕ := (x % 2^(32*(k+1)) + y % 2^(32*(k+1)) + 256) / 2^(32*k)

theorem add_split (P B x y c : ℕ) (hP : 0 < P) :
    (x+y+c)/P = (x%(P*B) + y%(P*B) + c)/P + B*(x/(P*B) + y/(P*B)) := by
  have e : x+y+c = (x%(P*B) + y%(P*B) + c) + P*(B*(x/(P*B) + y/(P*B))) := by
    have hx := Nat.mod_add_div x (P*B)
    have hy := Nat.mod_add_div y (P*B)
    generalize x%(P*B) = a at hx ⊢
    generalize x/(P*B) = q at hx ⊢
    generalize y%(P*B) = b at hy ⊢
    generalize y/(P*B) = r at hy ⊢
    subst hx hy
    ring
  rw [e,Nat.add_mul_div_left _ _ hP]

/-- Each accumulator is the carry of the previous one plus the next two words. -/
theorem addNat_succ (x y k : ℕ) :
    addNat x y (k+1) = addNat x y k / 2^32 + Fixed.word x (k+1) + Fixed.word y (k+1) := by
  have e₁ : 2^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  have e₂ : 2^(32*(k+1+1)) = 2^(32*k) * 2^32 * 2^32 := by rw [← pow_add,← pow_add]; rfl
  have hP : 0 < 2^(32*k) := by positivity
  unfold addNat Fixed.word
  rw [e₂,e₁]
  generalize 2^(32*k) = P at hP
  rw [← Nat.div_div_eq_div_mul,add_split P (2^32) _ _ 256 hP,
    Nat.add_mul_div_left _ _ (by decide),Nat.mod_mod_of_dvd x (Dvd.intro _ rfl),
    Nat.mod_mod_of_dvd y (Dvd.intro _ rfl),Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_div_self]
  exact (Nat.add_assoc _ _ _).symm


theorem addNat_word (x y k : ℕ) : Fixed.word (x+y+256) k = addNat x y k % 2^32 := by
  have e : 2^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  unfold addNat Fixed.word
  rw [e,add_split (2^(32*k)) (2^32) x y 256 (by positivity),Nat.add_mul_mod_self_left]


theorem add_lt (m : Mode) (x y i : ℕ) : add m x y i < 2^64 := by
  cases i <;> exact Nat.mod_lt _ (by decide)

theorem add_eq (m : Mode) (x y : ℕ) : ∀ i, add m x y i = addNat x y i
  | 0 => by
    have hx := Fixed.word_lt x 0
    have hy := Fixed.word_lt y 0
    have e : addNat x y 0 = Fixed.word x 0 + Fixed.word y 0 + 256 := by
      simp [addNat,Fixed.word]
    rw [add,input_eq,extend_eq hy,e]
    omega
  | i+1 => by
    have hx := Fixed.word_lt x (i+1)
    have hy := Fixed.word_lt y (i+1)
    have hk := add_lt m x y i
    rw [add,input_eq,extend_eq hy,Product.up_eq hk,addNat_succ,← add_eq m x y i]
    omega

theorem digit (m : Mode) (x y i : ℕ) (hi : i < 8) :
    IntOp.narrow (add m x y i) = Fixed.word (upper x y) i := by
  rw [IntOp.narrow,Nat.mod_eq_of_lt (add_lt _ _ _ _),add_eq,upper,
    Window.cover (n:=8) hi,addNat_word]

theorem sixth (m : Mode) (x y : ℕ) :
    Window.low (add m x y 6) = Fixed.word (upper x y) 6 := by
  rw [Window.low_eq,add_eq,upper,Window.cover (n:=8) (by decide : 6 < 8),addNat_word]

theorem top_eq (m : Mode) (x y z : ℕ) (hz : z = Fixed.word x 7) :
    top m x y z = Fixed.word (upper x y) 7 := by
  have h := add_lt m x y 6
  rw [top,hz,Product.up_eq h,upper,Window.cover (n:=8) (by decide : 7 < 8),
    addNat_word,show 7 = 6+1 by decide,addNat_succ,← add_eq m x y 6,IntOp.narrow]
  omega

end Endpoints

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
