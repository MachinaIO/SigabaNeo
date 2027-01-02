import SigabaNeoStd.GPU.Staged.Controller
import SigabaNeoStd.Lattices.GPU.Runtime.Digits

/-! Assemble the event directly from two bit fields. The body and header
are packed separately. A widening add joins the tag and delimiter with all
payload words, including a last partial word. Their lengths depend on the
actual event. No logical lookup is used to produce the device output. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open SigabaNeo.Circuit
namespace Event

variable {l : List Artifact} (h : HasImages l) {ops : ℕ}

def raw : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * raw bs

theorem raw_eq (bs : List Bool) : wordCode bs = raw bs + 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [wordCode,raw,ih,List.length_cons,pow_succ]; omega

def payload : SigabaNeo.Circuit.Event ops → ℕ
  | .inl bs => 4 * raw bs
  | .inr (.inl n) => 4 * n
  | .inr (.inr (i,bs)) => 4 * (i.val + 2^(ops.log2+1) * raw bs)

def header : SigabaNeo.Circuit.Event ops → ℕ
  | .inl bs => 4 * 2^bs.length
  | .inr (.inl _) => 1
  | .inr (.inr (_,bs)) => 4 * (2^(ops.log2+1) * 2^bs.length) + 2

theorem fields (e : SigabaNeo.Circuit.Event ops) : payload e + header e = eventCode e := by
  rcases e with bs|n|⟨i,bs⟩
  · rw [payload,header,eventCode,raw_eq,Nat.mul_add]
  · rfl
  · rw [payload,header,eventCode,raw_eq,Nat.mul_add (2^_),← Nat.add_assoc i.val]
    omega

def emit (e : SigabaNeo.Circuit.Event ops) : Checked l ℕ :=
  let w := (max (payload e) (header e)).log2 + 1
  (Digits.add h 1 w (fun _ => payload e) (fun _ => header e)).map fun z => z 0

theorem value_emit (e : SigabaNeo.Circuit.Event ops) : (emit h e).value = eventCode e := by
  have lim : max (payload e) (header e) < 2^((max (payload e) (header e)).log2+1) :=
    Nat.lt_log2_self
  simp only [emit,Checked.value_map]
  rw [Digits.value_add _ _ _ _ (by decide : 0 < 1) (lt_of_le_of_lt (le_max_left _ _) lim)
    (lt_of_le_of_lt (le_max_right _ _) lim),fields]

theorem active (e : SigabaNeo.Circuit.Event ops) : 0 < (emit h e).plan.count (fun _ => 1) := by
  let w := (max (payload e) (header e)).log2 + 1
  have hn : 0 < 1 * Digits.width w 32 := Nat.mul_pos Nat.one_pos (Digits.positive _ _)
  simp only [emit,Digits.add,Arrays.add,Checked.tabulate,Checked.count_map]
  rw [Checked.batch,LaunchPlan.count]
  refine Finset.sum_pos (fun j _ => ?_) ⟨Checked.Page.locate capacity_pos 0 hn,Finset.mem_univ _⟩
  rw [Checked.count_map,Launch.count]; exact Nat.one_pos

def encoder : Hardware.Staged.Emitter l where
  emit := emit h
  correct := value_emit h
  active := active h

end Event
end SigabaNeo.Lattices.GPU.Runtime
