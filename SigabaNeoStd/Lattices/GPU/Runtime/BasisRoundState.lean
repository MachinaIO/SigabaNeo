import SigabaNeoStd.Lattices.GPU.Runtime.BasisTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Nearest-integer conversion consumes one stored digit per division.
The high and low words live in distinct registers. For a source modulus
of 2^64 the two words already are the quotient and remainder. -/

namespace Input
variable (v : Input) (i k j : ℕ)
def quot := (v.stream i).quotient (v.p k) j
def half := (v.stream i).half (v.p k) j
def numerator := (v.stream i).numerator (v.p k) j
def rem := (v.stream i).remainder (v.p k) j
variable (L : PtxHeapLayout 1 1)
def roundRegs : Bindings :=
  [(619,j),(617,(v.half i k j).toNat),(620,(Mixed.radix (v.p k%B)).1),
    (621,(Mixed.radix (v.p k%B)).2)] ++ v.targetRegs L i k
def roundedAt := point 898 ([(617,(v.half i k (v.size i)).toNat),(616,v.quot i k (v.size i))]
    ++ v.targetRegs L i k)
def roundHead :=
  if j < v.size i then point 760 ((616,v.quot i k j)::v.roundRegs i k j L)
  else v.roundedAt i k L
def dividing :=
  let a := DoubleWord.limbs (v.numerator i k j)
  point 787 ([(630,a.1),(616,a.2),(644,v.q i j%B),(641,(v.atSource i j).index)]
    ++ v.roundRegs i k j L)
def divided :=
  let q := v.q i j%B
  point 871 ([(630,v.rem i k j),(616,v.quot i k (j+1)),(644,q),
    (645,AluOp.apply (.setp .eq 64 true) [q,0])] ++ v.roundRegs i k j L)
end Input

theorem quot_lt (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) (hj : j ≤ v.size i) :
    v.quot i k j < v.p k := ((h.stream hi).take hj).lower (h.p hk).1

theorem numerator_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) (hj : j < v.size i) :
    Mixed.mac (v.p k%B) (v.digit i j) (v.quot i k j) = limbs (v.numerator i k j) := by
  rw [Mixed.mac_eq (h.p hk).1 (h.p hk).2 (h.digit64 hi hj)
    ((quot_lt h hi hk hj.le).trans_le (h.p hk).2),mul_comm]
  rfl

theorem bound (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) (hj : j < v.size i) :
    v.numerator i k j < B*B := by
  rw [Input.numerator,Mixed.Series.numerator,mul_comm]
  exact Mixed.fits (h.p hk).2 (h.digit64 hi hj) ((quot_lt h hi hk hj.le).trans_le (h.p hk).2)

theorem quotient_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs)
    (hj : j < v.size i) (small : v.q i j < B) :
    Wide.divide (limbs (v.numerator i k j)) (v.q i j) = (v.quot i k (j+1),v.rem i k j) := by
  have next : v.quot i k (j+1) = v.numerator i k j/v.q i j :=
    ((h.stream hi).take hj.le).advance _
  rw [next,Wide.divide_eq (bound h hi hk hj) (h.q hi hj).1 small
    (next.symm.trans_lt ((quot_lt h hi hk hj).trans_le (h.p hk).2))]
  rfl

theorem fullBase (h : Valid v) (hi : i < v.work) (k : ℕ) (hj : j < v.size i)
    (full : v.q i j = B) :
    (limbs (v.numerator i k j)).2 = v.quot i k (j+1) ∧
    (limbs (v.numerator i k j)).1 = v.rem i k j := by
  have next : v.quot i k (j+1) = v.numerator i k j/v.q i j :=
    ((h.stream hi).take hj.le).advance _
  have rem : v.rem i k j = v.numerator i k j%v.q i j := rfl
  rw [next,rem,full]
  exact ⟨rfl,rfl⟩

theorem half_eq (h : Valid v) (hi : i < v.work) (k : ℕ) (hj : j < v.size i) :
    Mixed.flag (v.q i j%B) (v.rem i k j) (v.half i k j).toNat = (v.half i k (j+1)).toNat := by
  have lt : v.rem i k j < B := (Nat.mod_lt _ (h.q hi hj).1).trans_le (h.q hi hj).2
  exact (Mixed.flag_eq (h.q hi hj).1 (h.q hi hj).2 lt (v.half i k j)).trans
    (congrArg Bool.toNat (((h.stream hi).take hj.le).half_step (v.p k)).symm)

theorem rounded_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) :
    sumWord (v.half i k (v.size i)).toNat (v.quot i k (v.size i)) (v.p k%B) =
      v.rounded i k := by
  have lo := (h.target k hk).1
  have lt : (v.half i k (v.size i)).toNat < v.p k := by
    cases v.half i k (v.size i) <;> simp <;> omega
  rw [Reduction.sum_eq lt (quot_lt h hi hk le_rfl) (h.p hk).2,add_comm]
  rfl


end SigabaNeo.Lattices.GPU.Runtime.Basis
