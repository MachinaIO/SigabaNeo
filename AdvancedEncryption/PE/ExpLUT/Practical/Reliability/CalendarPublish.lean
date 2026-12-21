import PE.ExpLUT.Practical.Reliability.CalendarLanes

/-! Indexing published values by the original lane removes the completion-order permutation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch
variable {ι σ β : Type} [DecidableEq ι]

def lookup (l : List (ι × β)) (i : ι) := l.findSome? fun p =>
  if p.1 = i then some p.2 else none

theorem by_key {q : ι → β} {xs : List ι} {ys : List (ι × β)}
    (hp : List.Perm (attach q xs) ys) (i : ι) (hi : i ∈ xs) :
    lookup ys i = some (q i) := by
  have all (p : ι × β) (h : p ∈ ys) : p.2 = q p.1 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr h)
    rfl
  have hm : (i,q i) ∈ ys := hp.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
  clear hp
  induction ys with
  | nil => cases hm
  | cons p ys ih =>
    rw [lookup,List.findSome?_cons]
    by_cases e : p.1=i
    · rw [ite_eq_left e,all p (by simp),e]
    · rw [ite_eq_right e]
      have h := (List.mem_cons.mp hm).resolve_left (fun h => e (congrArg Prod.fst h.symm))
      exact ih (fun p hp => all p (List.mem_cons_of_mem _ hp)) h

variable [Fintype ι]

def scatter (r : Option (List (ι × β))) : Option (ι → β) :=
  r.bind fun l => gather (lookup l)

theorem scatter_eq {r : Option (ι → β)} {xs : List ι} (cover : ∀ i, i ∈ xs)
    {out : Option (List (ι × β))} (h : Same (r.map fun q => attach q xs) out) :
    scatter out = r := by
  cases r with
  | none => cases h; rfl
  | some q =>
    simp only [Option.map_some] at h
    cases h with
    | some hp =>
      have he := funext fun i => by_key hp i (cover i)
      rw [scatter,Option.bind_some,he]
      simp [gather]

theorem replay (op : ι → σ → Action σ β) (fuel : ℕ) (s : ι → σ)
    (xs : List ι) (cover : ∀ i, i ∈ xs)
    {m : Memory (ι × σ)} (h : loaded m 0 (attach s xs)) :
    scatter (phase op fuel xs m) = gather (fun i => single (op i) fuel (s i)) :=
  scatter_eq cover (phase_spec op fuel s xs cover h)

#print axioms replay
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
