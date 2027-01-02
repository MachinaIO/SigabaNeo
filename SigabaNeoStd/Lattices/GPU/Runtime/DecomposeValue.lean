import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4300000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

/-! Centered representatives, initial half-up rounding and subsequent
balanced division with even quotient at a tie. These definitions use the
requested radix and shift, including values larger than the machine word. -/
namespace Input
def negative (v : Input) (i : ℕ) := v.balanced && decide (v.q i/2 < v.raw i)
def magnitude (v : Input) (i : ℕ) := if v.negative i then v.q i-v.raw i else v.raw i
def adjusted (v : Input) (i : ℕ) := v.magnitude i-(v.negative i).toNat
def rounded (a s : ℕ) := a/2^s + (a/2^(s-1))%2
def seed (v : Input) (i : ℕ) :=
  if v.shift = 0 then v.magnitude i else rounded (v.adjusted i) v.shift

def up (v : Input) (z : ℕ) :=
  let r := z%v.radix
  v.balanced && decide (r ≠ 0) &&
    (decide (v.radix-r < r) || (decide (z/v.radix%2 = 1) && decide (r = v.radix-r)))
def remaining (v : Input) (i : ℕ) : ℕ → ℕ
  | 0 => v.seed i
  | d+1 =>
    let z := remaining v i d
    z/v.radix+(v.up z).toNat
def rem (v : Input) (i d : ℕ) := v.remaining i d%v.radix
def flip (v : Input) (i d : ℕ) := v.up (v.remaining i d)
def mag (v : Input) (i d : ℕ) := if v.flip i d then v.radix-v.rem i d else v.rem i d
def minus (v : Input) (i d : ℕ) := v.negative i ^^ v.flip i d
def result (v : Input) (i d k : ℕ) :=
  let a := v.mag i d%v.p k
  if v.minus i d then (v.p k-a)%v.p k else a
def value (v : Input) (x : ℕ) := v.result (v.owner x) (v.digit x) (v.limb x)
end Input

theorem rounded_le (a : ℕ) {s : ℕ} (hs : 0 < s) : Input.rounded a s ≤ a := by
  have exp : 2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold Input.rounded
  by_cases z : a = 0
  · simp [z]
  have u : a/2^s ≤ a/2 := Nat.div_le_div_left exp (by decide)
  omega

namespace Valid

theorem raw (h : Valid v) (i : ℕ) : v.raw i < v.q i := Nat.mod_lt _ (h.q i).1
theorem magLimit (h : Valid v) (i : ℕ) : v.magnitude i < B ∧
    (v.balanced = true → v.magnitude i ≤ B/2) := by
  have := h.raw i
  have := (h.q i).2
  simp only [Input.magnitude,Input.negative,Bool.and_eq_true,decide_eq_true_eq]
  by_cases b : v.balanced = true
  · simp only [b,true_and]
    split <;> omega
  · simp [b];omega

theorem adj (h : Valid v) (i : ℕ) : (v.negative i).toNat ≤ v.magnitude i := by
  have := h.raw i
  unfold Input.magnitude
  cases v.negative i <;> simp;omega

theorem bounds (h : Valid v) (i d : ℕ) :
    v.remaining i d < B ∧ (v.balanced = true → v.remaining i d ≤ B/2) := by
  induction d with
  | zero =>
    have b : v.seed i ≤ v.magnitude i := by
      rw [Input.seed]
      split
      · exact le_rfl
      · exact (rounded_le _ (Nat.pos_of_ne_zero ‹_›)).trans (Nat.sub_le ..)
    exact ⟨b.trans_lt (h.magLimit i).1,fun e => b.trans ((h.magLimit i).2 e)⟩
  | succ d ih =>
    have b : v.remaining i d/v.radix ≤ v.remaining i d/2 :=
      Nat.div_le_div_left h.radix (by decide)
    have c : (v.up (v.remaining i d)).toNat ≤ 1 := by cases v.up (v.remaining i d) <;> decide
    rw [Input.remaining]
    exact ⟨by omega,fun e => by have := ih.2 e;omega⟩

theorem rem (h : Valid v) (i d : ℕ) : v.rem i d < B :=
  (Nat.mod_le ..).trans_lt (h.bounds i d).1

theorem flip (h : Valid v) (e : v.flip i d = true) :
    v.radix < B ∧ 0 < v.rem i d ∧ v.radix-v.rem i d ≤ v.rem i d := by
  have b := h.bounds i d
  simp only [Input.flip,Input.up,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  have a := b.2 e.1.1
  have u : v.remaining i d % v.radix ≤ v.remaining i d := Nat.mod_le ..
  have p : B ≤ v.radix → v.remaining i d/v.radix = 0 :=
    fun he => Nat.div_eq_of_lt (b.1.trans_le he)
  rw [Input.rem]
  by_cases he : B ≤ v.radix
  · have := p he;omega
  · omega

theorem mag (h : Valid v) (i d : ℕ) : v.mag i d < B := by
  rw [Input.mag]
  split
  · exact (Nat.sub_le ..).trans_lt (h.flip ‹_›).1
  · exact h.rem i d

end Valid
end SigabaNeo.Lattices.GPU.Runtime.Decompose
