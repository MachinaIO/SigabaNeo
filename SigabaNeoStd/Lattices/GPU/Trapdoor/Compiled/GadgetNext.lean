import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCenter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRow

/-! # Advancing from extra digits through the lift and positional digits -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 46000
set_option maxHeartbeats 5500000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def signedDigit (x : ℕ) := ofInt 128 (Lachesis.toInt 64 x)
def product (x w : ℕ) := (signedDigit x*w)%2^128

def correction (b : Stage p) (x : ℕ) :=
  Signed.magnitude x*b.scale%p.prime

def adjusted (b : Stage p) (x : ℕ) :=
  if Lachesis.toInt 64 x < 0 then Transform.Dot.addMod64 b.v (b.correction x) p.prime
  else Transform.subMod64 b.v (b.correction x) p.prime

def next (b : Stage p) (x : ℕ) : Stage p :=
  if b.i < p.extras then
    ⟨b.row,b.i+1,b.adjusted x,b.height,b.scale*p.s.base%p.prime⟩
  else if b.i = p.extras then
    ⟨b.row,b.i+1,b.v,(product x p.prime+b.v)%2^128,b.scale⟩
  else
    ⟨b.row,b.i+1,b.v,(b.height+2^128-product x b.weight)%2^128,b.scale⟩

def allowed (b : Stage p) (x : ℕ) :=
  b.i ≤ p.extras ∨ (-(p.radius:ℤ) ≤ Lachesis.toInt 64 x ∧ Lachesis.toInt 64 x ≤ p.radius)

instance (b : Stage p) (x : ℕ) : Decidable (b.allowed x) := by unfold allowed;infer_instance

def place (b : Stage p) :=
  if b.i < p.extras then p.length+b.i else p.digits-b.i

def written (p : Plan) (t j : ℕ) : Prop :=
  if j < p.length then 0 < j ∧ p.digits-j < t else j-p.length < t

def save (b : Stage p) (x : ℕ) (v : ℕ → ℕ) :=
  if b.i = p.extras then v else Function.update v b.place x

theorem next_row (b : Stage p) (x : ℕ) : (b.next x).row = b.row := by
  unfold next;split_ifs <;> rfl

theorem next_i (b : Stage p) (x : ℕ) : (b.next x).i = b.i+1 := by
  unfold next;split_ifs <;> rfl

theorem Valid.place_lt (h : b.Valid) : b.i ≠ p.extras → b.place < p.digits := by
  have := h.stage
  have := h.plan.count
  unfold place Plan.extras
  split <;> omega

theorem Valid.written_iff (h : b.Valid) (hj : j < p.digits) :
    written p (b.i+1) j ↔ written p b.i j ∨ (b.i ≠ p.extras ∧ j = b.place) := by
  have := h.plan.count
  have := h.stage
  unfold written place Plan.extras
  split_ifs <;> omega

theorem Valid.correction (h : b.Valid) (x : ℕ) : b.correction x < p.prime :=
  Nat.mod_lt _ (lt_of_lt_of_le (by decide) h.plan.prime.1)

theorem adjusted_lt (b : Stage p) (x : ℕ) : b.adjusted x < 2^64 := by
  unfold Stage.adjusted
  split
  · exact Ntt.sum64_lt ..
  · exact Ntt.sub64_lt ..

theorem Valid.next_height (h : b.Valid) (x : ℕ) : (b.next x).height < 2^128 := by
  unfold next
  split_ifs
  · exact h.height
  all_goals exact Nat.mod_lt _ (by decide)

theorem Valid.next_stage (h : b.Valid) (more : b.i+1 < p.digits)
    (x : ℕ) : (b.next x).Valid := by
  refine ⟨h.plan,(next_row _ _).trans_lt h.row,(next_i _ _).trans_lt more,
    ?_,h.next_height x,?_⟩
  · unfold next
    split_ifs
    · exact b.adjusted_lt x
    all_goals exact h.v
  unfold next
  split_ifs
  · have hp : 0 < p.prime := (by decide : 0 < 3).trans_le h.plan.prime.1
    exact (Nat.mod_lt _ hp).trans h.plan.prime.2
  all_goals exact h.scale
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
