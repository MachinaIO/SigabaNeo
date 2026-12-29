import PE.ExpLUT.RunEncSchoolbook

/-!
# Negacyclic block transforms

A length `2*B` transform has coefficients in the auxiliary ring of degree
`M = 2*m`. We retain two unsigned halves of a coefficient vector throughout.
Thus multiplication by a power of X is just a cyclic shift. Reduction of the
second half by subtraction is postponed until the inverse transform.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Schoolbook

structure Plan where
  l : ℕ
  d : ℕ
  hd : 0 < d

namespace Plan
variable (p : Plan)
def B := 2 ^ p.l
def m := p.B * p.d
def M := 2 * p.m
def P := 2 * p.M
def T := 2 * p.B
def step := 2 * p.d

theorem B_pos : 0 < p.B := by unfold B; positivity
theorem T_eq : p.T = 2 ^ (p.l + 1) := by rw [T, B, pow_succ']
theorem T_pos : 0 < p.T := by rw [p.T_eq]; positivity
theorem m_pos : 0 < p.m := Nat.mul_pos p.B_pos p.hd
theorem M_pos : 0 < p.M := Nat.mul_pos (by decide) p.m_pos
theorem P_pos : 0 < p.P := Nat.mul_pos (by decide) p.M_pos
theorem shift_M : p.step * p.B = p.M := by unfold step M m; ring
theorem shift_P : p.step * p.T = p.P := by rw [T, mul_left_comm, shift_M, P]
theorem shift_lt {k : ℕ} (hk : k < p.T) : k * p.step < p.P := by
  rw [← shift_P, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos (by decide) p.hd)
end Plan

abbrev Vec (R : Type*) := ℕ → R
variable {R : Type*} [CommRing R]
def embed (n width : ℕ) (x : Vec R) : Negacyclic R n :=
  ∑ i ∈ range width, x i • (monoX n : Negacyclic R n) ^ i

def view (p : Plan) (x : Vec R) := embed p.M p.P x
def root (p : Plan) : Negacyclic R p.M := monoX p.M ^ p.step
def chunk (p : Plan) (x : Vec R) (j t : ℕ) : R :=
  if j < p.B ∧ t < p.m then x (j * p.m + t) else 0

def right (w a : ℕ) (x : Vec R) (i : ℕ) : R :=
  x (if i < a then i + w - a else i - a)
def left (w a : ℕ) (x : Vec R) (i : ℕ) : R :=
  x (if i + a < w then i + a else i + a - w)
def rotate (p : Plan) (inv : Bool) (k : ℕ) (x : Vec R) : Vec R :=
  if inv then left p.P (k * p.step) x else right p.P (k * p.step) x

def horner (p : Plan) (inv : Bool) (x : ℕ → Vec R) (k : ℕ) : ℕ → Vec R
  | 0 => fun _ => 0
  | j+1 => rotate p inv k (fun i => horner p inv x k j i + x j i)
def trans (p : Plan) (inv : Bool) (x : ℕ → Vec R) (k : ℕ) := horner p inv x k p.T

def raw (p : Plan) (x y : Vec R) (k : ℕ) : R :=
  ∑ i ∈ range p.P, ∑ j ∈ range p.P, if i + j = k then x i * y j else 0

def cyclic (p : Plan) (x y : Vec R) (k : ℕ) := raw p x y k + raw p x y (p.P + k)
def freq (p : Plan) (x y : Vec R) (k : ℕ) :=
  cyclic p (trans p false (chunk p x) k) (trans p false (chunk p y) k)
def result (p : Plan) (x y : Vec R) (s : ℕ) := trans p true (freq p x y) s
def diff (p : Plan) (x : Vec R) (i : ℕ) := x i - x (p.M + i)
def spread (p : Plan) (v : ℕ → Vec R) (k : ℕ) : R :=
  ∑ s ∈ range p.T, ∑ t ∈ range p.M, if s * p.m + t = k then diff p (v s) t else 0
def fold3 (n : ℕ) (v : Vec R) (k : ℕ) := v k - v (n + k) + v (2 * n + k)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
