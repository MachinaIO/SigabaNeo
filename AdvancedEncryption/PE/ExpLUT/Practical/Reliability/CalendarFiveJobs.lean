import PE.ExpLUT.Practical.Reliability.CalendarSingleJobs

/-! Refine all 640 possible attempts of a signed extension coordinate. The cutoff skips one candidate and exhaustion consumes the reservation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus.Scalar
open Call LoopSpec
set_option maxRecDepth 2700

def five (r j count : ℕ) : LoopSpec :=
  ⟨.key,j*noise,3,count*32768,5,fun c => candidateStart c r⟩

def accepted (v : ℤ) := if Cursor.outside Extension.long.cutoff v then none else some v

def status : Option (Option ℤ) → Status ℤ
  | none => .fault
  | some z => response accepted z

theorem controls (r j count : ℕ) (probe : ℕ → Option (Option ℤ)) :
    (five r j count).control (status ∘ probe) =
      Batch.extension Extension.long.cutoff probe := by
  funext t
  rw [LoopSpec.control,Batch.extension,Function.comp_apply]
  by_cases h : 128*5 ≤ t
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  rw [ite_eq_right h,ite_eq_right (show ¬(t ≥ 128*(five r j count).candidates) from h)]
  cases probe t with
  | none => rfl
  | some a =>
    cases a with
    | none => rfl
    | some z =>
      by_cases ho : Cursor.outside Extension.long.cutoff z
      · simp [status,response,accepted,ho,transition,five]
      · simp [status,response,accepted,ho,transition]

variable {r j count : ℕ}

theorem five_fits (r : ℕ) (hc : 0 < count) (hj : j+count ≤ 699196) :
    (five r j count).Fits r :=
  ⟨show 0 < 5 by decide,rfl,fun c h =>
    Region.extension_safe r ⟨c,h⟩ (Region.guard_poly hc hj)⟩

theorem five_job (r : ℕ) (l : List Packet) (hl : keyWords r ≤ l.length)
    (hj : j+count ≤ 699196) (i : Fin (count*32768)) :
    (five r j count).Implements l i.val (readGaussian Cursor.spec accepted)
      (status ∘ Cursor.fetch r l (Region.slotAt hj i)) := by
  intro data lane t ht rep
  change t < 640 at ht
  have h := Region.payload_candidate (r:=r) hj i ⟨t,ht⟩ rep
  have hz : Cursor.fetch r l (Region.slotAt hj i) t =
      some (Cursor.choices r l (Region.slotAt hj i) (t/128) (t%128)) := by
    have he := Cursor.exact_fetch r l (Region.slotAt hj i) hl (t/128) (by omega)
      (t%128) (by omega)
    rwa [show t/128*128+t%128=t by omega] at he
  change readThree data (lane*3) Cursor.spec = some (Cursor.fetch r l (Region.slotAt hj i) t) at h
  rw [readGaussian,h,Function.comp_apply,hz]
  exact ⟨rfl,response_ok _ _⟩

theorem five_loop {p : Provider} {ids : Ids} {z : Buffers r} (hp : Realizes p ids z)
    (hj : j+count ≤ 699196) {start active : ℕ}
    (ha : 0 < active) (hm : start+active ≤ count*32768)
    (i : Fin active) (next : ℕ → ℕ → ℕ) :
    let q := five r j count
    let idx := (⟨start+i.val,by omega⟩ : Fin (count*32768))
    ∃ m, read p r ⟨.key,ids .key,q.area.first start active⟩ = .ok m ∧
      q.loop p ids r idx.val (readGaussian Cursor.spec accepted) next 640 m i.val 0 =
        some (Cursor.tryFive r (Bus.stage z .key) (Region.slotAt hj idx)).join := by
  let idx : Fin (count*32768) := ⟨start+i.val,by omega⟩
  have he := started hp (five_fits r (by omega : 0 < count) hj) ha hm i
    (five_job r _ (by rw [stage_length];exact le_rfl) hj idx) next
  rw [controls] at he
  exact he.imp fun m h => ⟨h.1,h.2.trans (congrArg some
    (Batch.extension_slot r (Bus.stage z .key) (Region.slotAt hj idx)))⟩

#print axioms five_job
#print axioms five_loop
end Bus.Scalar

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
