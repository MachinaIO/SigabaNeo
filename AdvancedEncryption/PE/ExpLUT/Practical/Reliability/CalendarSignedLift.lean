import PE.ExpLUT.Practical.Reliability.CalendarSignedDigits

/-! The live two-prime lift is safe and computes a full preimage before the host cutoff and equation test. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Signed
open PackedRing SpectralSampler
set_option maxRecDepth 2600

variable (l : List Packet) (j : ℕ) (I : Input calendar)

theorem extent (h : j+B ≤ l.length) :
    j+Job.seedCount*384+Job.seedCount*384 ≤ l.length ∧
    j+Job.firstPart*384+calendar.n*calendar.tau*384 ≤ l.length := by
  have he := Job.size
  rw [Job.total,Nat.add_mul] at he
  have hg : j+Job.firstPart*384+calendar.n*calendar.tau*384 ≤ l.length := by
    rw [Nat.add_assoc,he]; exact h
  refine ⟨?_,hg⟩
  rw [Nat.add_assoc,← Nat.add_mul]
  exact (Nat.le_add_right _ _).trans hg

theorem range (h : j+B ≤ l.length) (ha : Source.Admitted calendarProfile I.T 21000)
    {x : AnchorInt} (hx : perturb l j I = some x) :
    ∃ s : Seeds calendarProfile, Rounded I s x (packets l (j+Job.seedCount*384)) := by
  obtain ⟨s,_,he⟩ := Option.bind_eq_some_iff.mp hx
  exact ⟨s,rounded l _ I s ha (extent l j h).1 he⟩

def anchor (x : AnchorInt) (v : Compact.R calendar) :=
  (Twin.rows l v (j+Job.firstPart*384)).map fun u => lift I.T x (digits v u)

theorem anchor_eq {w : List Bool} (hm : master factors w = some I.T)
    (h : j+B ≤ l.length) (x : AnchorInt) :
    let v := syndrome I (encodeAnchor x)
    (anchor l j I x v).map encodeAnchor = Queued.finish l j I (encodeAnchor x) := by
  intro v
  let b := j+Job.firstPart*384
  have hg := (extent l j h).2
  change (Option.map (fun u => lift I.T x (digits v u)) (Twin.rows l v b)).map _ =
    ((Twin.rows l v b).map (Twin.unpack v)).map (fun d => encodeAnchor x + stack I.T d)
  cases ht : Twin.rows l v b with
  | none => rfl
  | some u =>
    have hc := ht
    rw [Twin.rows_eq] at hc
    simp only [Option.map_some,lift_eq l v b I.T x hg ht,complete_eq hm x (finite l v b hg ht),
      Twin.unpack_eq l v b hg hc]

theorem safety {w : List Bool} (hm : master factors w = some I.T)
    (ha : Source.Admitted calendarProfile I.T 21000) (h : j+B ≤ l.length)
    {x : AnchorInt} (hx : perturb l j I = some x) (v : Compact.R calendar)
    {y : AnchorInt} (hy : anchor l j I x v = some y) :
    (∀ i, |x i| < 2^61) ∧ (∀ i, |y i| < 2^63) := by
  obtain ⟨s,hs⟩ := range l j I h ha hx
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hy
  have hg := (extent l j h).2
  rw [lift_eq l v _ I.T x hg hu]
  exact ⟨round_bounds ha hs,complete_safe hm ha hs (finite l v _ hg hu)⟩

theorem equation {w : List Bool} (hm : master factors w = some I.T)
    (h : j+B ≤ l.length) {x y : AnchorInt}
    (hy : anchor l j I x (syndrome I (encodeAnchor x)) = some y) :
    row I (encodeAnchor y) = I.u := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hy
  have hg := (extent l j h).2
  rw [lift_eq l _ _ I.T x hg hu]
  exact complete_preimage I hm x (finite l _ _ hg hu)

#print axioms anchor_eq
#print axioms safety
#print axioms equation
end Signed

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
