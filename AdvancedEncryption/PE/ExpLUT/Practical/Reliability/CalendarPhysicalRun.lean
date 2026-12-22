import PE.ExpLUT.Practical.Reliability.CalendarIssuedTile

/-! Connect the actual signed CPU master to packed KeyGen, replayed ciphertext and final singleton bit. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Device
open Call Correctness
set_option maxRecDepth 3200

variable {r : ℕ} (s : Plan) (guarded : Bool) (x : Attr calendar) (b : Bool) (z : Buffers r)

def cpu := PackedSampler.decoded factors (tape (List.ofFn z.s))

theorem cpu_matches {K : PK calendar} {T : Trap calendar} (h : Call.master z = some (K,T)) :
    PackedSampler.MasterOf (cpu z) (⟨0,T,0⟩ : Input calendar) := by
  rw [Call.master,Load.setup_eq _ (by rw [List.length_ofFn])] at h
  exact PackedSampler.actual_master (PackedRing.setup_master h)

def selectKey (K : PK calendar) (T : Trap calendar) :=
  if Block.permit guarded T then issue s r (List.ofFn z.k) K T (cpu z) else none

def execute : Option Bool :=
  (Block.start (List.ofFn z.s)).bind fun p =>
    (selectKey s guarded z p.1 p.2).bind fun a =>
      (Block.query (List.ofFn z.e) x b).bind (Block.answer r (List.ofFn z.k) p.1 a)

def observe : Core.Transcript :=
  match Block.start (List.ofFn z.s) with
  | none => ([],[],[],[])
  | some (K,T) =>
    Block.record r (List.ofFn z.k) K T (selectKey s guarded z K T)
      (Block.query (List.ofFn z.e) x b)

theorem execute_eq :
    (execute s guarded x b z).toList = (observe s guarded x b z).2.2.2 := by
  unfold execute observe
  cases Block.start (List.ofFn z.s) with
  | none => rfl
  | some p => cases p; rfl

theorem observe_eq (h : guarded = true ∨ ¬excluded z) :
    observe s guarded x b z = Block.observe guarded x b z := by
  rw [observe,Block.observe,Block.starts]
  cases hs : Call.master z with
  | none => rfl
  | some p =>
    obtain ⟨K,T⟩ := p
    simp only [selectKey,Block.selectKey]
    by_cases he : Block.permit guarded T = true
    · have ha : admissible T := by
        rcases h with rfl|hz
        · exact (Block.granted T).mp he
        · by_contra hn
          exact hz ⟨K,T,hs,hn⟩
      rw [ite_eq_left he,ite_eq_left he,
        issue_eq s _ _ K T (cpu_matches z hs) ha (by rw [List.length_ofFn])]
    · rw [ite_eq_right he,ite_eq_right he]

theorem list_inj {α : Type} : Function.Injective (@Option.toList α) := by
  intro u v
  cases u <;> cases v <;> simp

theorem bit_eq (h : guarded = true ∨ ¬excluded z) :
    execute s guarded x b z = Block.execute guarded x b z := by
  apply list_inj
  rw [execute_eq,observe_eq s guarded x b z h,Block.execute_eq]

#print axioms observe_eq
#print axioms bit_eq
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
