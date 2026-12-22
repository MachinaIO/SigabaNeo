import PE.ExpLUT.Practical.Reliability.CalendarInjective

/-! A constructive byte callback, stage separation and injection of arbitrary finite packets into one invocation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2300

/-- Explicit byte provider. The destination address is contiguous and
the source steps over the unused interval between successive records. -/
def copy (b : Bank) (q : Request) (offset : ℕ) : UInt8 :=
  let x := offset/8
  let d := q.rect
  let row := x/d.width
  let col := x%d.width
  b q.stage q.id (d.first+row*d.stride+col) ⟨offset%8,Nat.mod_lt _ (by decide)⟩

def callback (b : Bank) : Provider := fun q =>
  .returned (size q.rect) (copy b q)

theorem offsets (d : Read) (i : d.Index) :
    ordinal d i/d.width = i.1.val ∧ ordinal d i%d.width = i.2.val := by
  have hp := Fin.pos i.2
  rw [ordinal,Nat.mul_comm i.1.val,Nat.mul_add_div hp,Nat.div_eq_of_lt i.2.isLt,
    Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.2.isLt]
  exact ⟨rfl,rfl⟩

theorem copied (b : Bank) (q : Request) : served b q (copy b q) := by
  intro i j
  obtain ⟨h,g⟩ := offsets q.rect i
  have ht : (8*ordinal q.rect i + j.val) / 8 = ordinal q.rect i := by
    rw [Nat.mul_add_div (by decide : 0 < 8),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have hb : (⟨(8*ordinal q.rect i + j.val)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = j := by
    apply Fin.ext
    change (8*ordinal q.rect i + j.val)%8 = j.val
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  dsimp only [copy]
  rw [ht,h,g,hb]
  rfl

theorem callback_ok (b : Bank) (r : ℕ) (ids : Ids) : Supplies (callback b) b r ids :=
  fun _ _ _ => ⟨_,rfl,copied _ _⟩

variable {r : ℕ}

/-- A fixed finite invocation can be installed into a larger external
bank. The other invocation numbers and out-of-range words are untouched. -/
def install (b : Bank) (ids : Ids) (z : Buffers r) : Bank :=
  fun s id i => if id = ids s then ((stage z s)[i]?).getD (b s id i) else b s id i

theorem unrelated (b : Bank) (ids : Ids) (z : Buffers r)
    (s : Domain) {id : UInt64} (h : id ≠ ids s) :
    install b ids z s id = b s id := by
  funext i;rw [install,ite_eq_right h]

theorem snapshot_install (b : Bank) (ids : Ids) (z : Buffers r) :
    snapshot (install b ids z) ids r = z := by
  cases z with
  | mk s k e =>
    simp only [snapshot,install,ite_true,stage,List.getElem?_ofFn,
      Fin.isLt,dite_eq_left,Option.getD_some,Fin.eta]

theorem complete (b : Bank) (ids : Ids) (z : Buffers r) :
    Realizes (callback (install b ids z)) ids z := by
  have h := realizes (callback_ok (install b ids z) r ids)
  rw [snapshot_install] at h
  exact h

#print axioms copied
#print axioms complete
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
