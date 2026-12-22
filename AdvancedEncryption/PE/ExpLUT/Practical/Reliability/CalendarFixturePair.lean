import PE.ExpLUT.Practical.Reliability.CalendarFixtureLocal

/-! Two independent local retry registers for each generated gadget job. The invalid third status and fuel exit are unreachable. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus Bus.Gadget Twin
set_option maxRecDepth 3200

def pairHeap (r : ℕ) (ids : Ids) (j : ℕ) (i : Twin.Lane) (u w : ℕ) :=
  localWord r ids .key (region j) (rank i) (fun d => (0,if d=0 then u else w))

variable {r j u w : ℕ} (ids : Ids) (i : Twin.Lane) (v : Compact.R calendar)
theorem pair_ready (ha : (region j).Fits (limit r .key)) (hu : u<128) (hw : w<128) :
    Gadget.live (Bus.stage (service r ids).view .key) j i
      (pairHeap r ids j i u w) 0 u w := by
  refine words_eq (a:=region j) ids (fun d => (0,if d=0 then u else w))
    (rank i).isLt ?_ ?_
  · intro d
    simpa only [Region.shifted,zero_add] using ha
  · intro d
    split <;> assumption

/-- The generated loop redraws only the indicated cursor. The other
triple is reconstructed from the same counter on the next iteration. -/
def steps (f : ℕ → ℕ → Response) :
    ℕ → ℕ → ℕ → Option (Option Z)
  | 0,_,_ => none
  | n+1,u,w =>
    match f u w with
    | .arithmetic => none
    | .done a b => some (some (a,b))
    | .one => if u+1 ≥ 128 then some none else steps f n (u+1) w
    | .two => if w+1 ≥ 128 then some none else steps f n u (w+1)

def paired (r : ℕ) (ids : Ids) (j : ℕ) (i : Twin.Lane) (v : Compact.R calendar) :=
  steps (fun u w => kernel v i (pairHeap r ids j i u w) 0)

theorem routed (f : ℕ → ℕ → Response) (src : ℕ × ℕ → Batch.Action (ℕ × ℕ) Z)
    (reached : ℕ → Prop)
    (step : ∀ u w, u < 128 → w < 128 → reached u →
      code (f u w) ≤ 2 ∧ action u w (f u w) = src (u,w) ∧
        (f u w = .one → reached (u+1)))
    (last : ∀ n u w, u ≥ 128 ∨ w ≥ 128 → Batch.single src n (u,w) = none)
    (fuel : ℕ) (hu : u<128) (hw : w<128) (hen : 256 ≤ u+w+fuel)
    (hp : reached u) : steps f fuel u w = some (Batch.single src fuel (u,w)) := by
  induction fuel generalizing u w with
  | zero => omega
  | succ n ih =>
    obtain ⟨hc,he,hs⟩ := step u w hu hw hp
    rw [steps,Batch.single,← he]
    cases hk : f u w with
    | arithmetic => rw [hk] at hc; exact (by decide : ¬3 ≤ 2) hc |>.elim
    | done a b => rfl
    | one =>
      dsimp only [action]
      split
      · rename_i h; rw [last _ _ _ (Or.inl h)]
      · exact ih (by omega) hw (by omega) (hs hk)
    | two =>
      dsimp only [action]
      split
      · rename_i h; rw [last _ _ _ (Or.inr h)]
      · exact ih hu (by omega) (by omega) hp

theorem pair_eq (ha : (region j).Fits (limit r .key)) (fuel : ℕ)
    (hu : u<128) (hw : w<128) (hen : 256 ≤ u+w+fuel)
    (hp : Past (Bus.stage (service r ids).view .key) v j i u) :
    paired r ids j i v fuel u w =
      some (Batch.single (process (Bus.stage (service r ids).view .key) v j i) fuel (u,w)) := by
  unfold paired
  exact routed _ _ (Past (Bus.stage (service r ids).view .key) v j i)
    (fun _ _ h₁ h₂ h₃ => Gadget.response _ v j i (Gadget.extent _ ha) h₁ h₂ h₃
      (pair_ready ids i ha h₁ h₂)) (Gadget.ended _ _ _ _) fuel hu hw hen hp

theorem gpv (row : Fin 256) (t : Fin r) :
    let base := columnBase r row t+Job.firstPart*384
    paired r ids base i v 256 0 0 =
      some (both (Bus.stage (service r ids).view .key) v base i) := by
  have h : (region (columnBase r row t+Job.firstPart*384)).Fits (limit r .key) :=
    (Region.column_ranges row t).2.2
  dsimp only
  rw [← Twin.run]
  exact pair_eq ids i v h _ (by decide) (by decide) le_rfl (Gadget.begin _ _ _ _)

#print axioms pair_eq
#print axioms gpv

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
