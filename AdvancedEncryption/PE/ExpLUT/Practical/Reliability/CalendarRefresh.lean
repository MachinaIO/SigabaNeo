import PE.ExpLUT.Practical.Reliability.CalendarMove

/-! Prove the concrete callback and the in-place compaction maintain the logical trial at every lane and draw. -/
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
namespace Region
set_option maxRecDepth 2500

def shifted (a : Region) (gap : ℕ) := {a with base := gap+a.base}

abbrev CursorAt (a : Region) := Fin a.draws → ℕ × ℕ

def represents (a : Region) (l : List Packet) (h : Heap)
    (lane idx : ℕ) (c : a.CursorAt) :=
  ∀ (u : Fin a.draws) (j : Fin a.width),
    h (a.pos lane u j) =
      .ready ((a.shifted (c u).1).value l idx u (c u).2 j)

variable {a : Region} {r : ℕ} {p : Provider} {ids : Ids} {z : Buffers r}
  {s : Domain} {m : Heap} {i k idx : ℕ} {c : a.CursorAt}

theorem initialize_tile (hp : Realizes p ids z) (ha : a.Fits (limit r s))
    {start active : ℕ} (hl : 0 < active) (hh : start+active ≤ a.jobs) :
    ∃ h, read p r ⟨s,ids s,a.first start active⟩ = .ok h ∧
    ∀ i : Fin active, a.represents (stage z s) h i (start+i.val) (fun _ => (0,0)) := by
  obtain ⟨h,hr,he⟩ := initial_read hp ha hl hh
  refine ⟨h,hr,fun i w j => ?_⟩
  have h0 : a.shifted 0 = a := by simp [shifted]
  rw [part,h0]
  exact he i w j

theorem refresh (hp : Realizes p ids z)
    {gap t : ℕ} (ha : (a.shifted gap).Fits (limit r s))
    (h : a.represents (stage z s) m i idx c) (hi : idx < a.jobs)
    (w : Fin a.draws) (ht : t < 128) (k : ℕ) :
    ∃ data, read p r ⟨s,ids s,(a.shifted gap).again idx w t⟩ = .ok data ∧
      a.represents (stage z s) (a.replace m i k w data) k idx (Function.update c w (gap,t)) ∧
      ∀ (l : ℕ), l ≠ k → ∀ (u : Fin a.draws) (j : Fin a.width),
        a.replace m i k w data (a.pos l u j) = m (a.pos l u j) := by
  obtain ⟨data,hr,hv⟩ := retry_read hp ha hi w.isLt ht
  refine ⟨data,hr,?_,a.other_lane m i k w data⟩
  intro u j
  by_cases he : u = w
  · subst u
    rw [refreshed,Function.update_self]
    exact hv j
  · rw [sibling _ _ _ _ _ _ _ he,Function.update_of_ne he]
    exact h u j

theorem scan (hp : Realizes p ids z)
    {gap t : ℕ} (ha : (a.shifted gap).Fits (limit r s))
    (h : a.represents (stage z s) m i idx c) (hi : idx < a.jobs)
    (w : Fin a.draws) (ht : t < 128) (hk : k ≤ i) :
    ∃ data, read p r ⟨s,ids s,(a.shifted gap).again idx w t⟩ = .ok data ∧
      a.represents (stage z s) (a.replace m i k w data) k idx (Function.update c w (gap,t)) ∧
      (k = i ∨ k*a.words+a.words ≤ i*a.words) ∧
      ∀ l orig state, (l < k ∨ i < l) → a.represents (stage z s) m l orig state →
        a.represents (stage z s) (a.replace m i k w data) l orig state := by
  obtain ⟨d,hd,hm,he⟩ := refresh hp ha h hi w ht k
  refine ⟨d,hd,hm,?_,?_⟩
  · exact hk.eq_or_lt.imp_right (regions a)
  · intro l orig state hl hold u j
    rw [he l (by omega)]
    exact hold u j

#print axioms initialize_tile
#print axioms refresh
#print axioms scan
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
