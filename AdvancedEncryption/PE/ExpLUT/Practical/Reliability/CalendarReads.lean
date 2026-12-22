import PE.ExpLUT.Practical.Reliability.CalendarRectangle

/-! Read the active tile and refresh the selected draw. The same initial word can be replayed separately from its neighbors. -/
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
set_option maxRecDepth 2700
namespace Region
variable {p : Provider} {ids : Ids} {r : ℕ} {s : Domain} {z : Buffers r} {a : Region}

/-- value is independent of which active wave currently contains the lane. -/
def value (a : Region) (l : List Packet) (idx draw trial j : ℕ) :=
  Lookup.fetch l (a.address idx draw trial+j)

theorem initial_read (hp : Realizes p ids z) (ha : a.Fits (limit r s))
    {start active : ℕ} (hl : 0 < active) (hh : start+active ≤ a.jobs) :
    ∃ m, read p r ⟨s,ids s,a.first start active⟩ = .ok m ∧
      ∀ (i : Fin active) (w : Fin a.draws) (j : Fin a.width),
        m (i.val*(a.draws*a.width)+w.val*a.width+j.val) =
          .ready (a.value (stage z s) (start+i.val) w 0 j) := by
  obtain ⟨m,hm,hv⟩ := hp s _ (first_safe ha hl hh)
  refine ⟨m,hm,?_⟩
  intro i w j
  have h := hv (a.atStart (start := start) i w j)
  rw [(locations i w j).1,(locations i w j).2] at h
  exact h

theorem retry_read (hp : Realizes p ids z) (ha : a.Fits (limit r s))
    {i w t : ℕ} (hi : i < a.jobs) (hw : w < a.draws) (ht : t < 128) :
    ∃ m, read p r ⟨s,ids s,a.again i w t⟩ = .ok m ∧
      ∀ j : Fin a.width, m j.val = .ready (a.value (stage z s) i w t j) := by
  obtain ⟨m,hm,hv⟩ := hp s _ (again_safe ha hi hw ht)
  refine ⟨m,hm,?_⟩
  intro j
  have h := hv (a.atRetry (i:=i) (w:=w) (t:=t) j)
  rw [(refill j).1,(refill j).2] at h
  exact h

theorem stable (hp : Realizes p ids z) (ha : a.Fits (limit r s))
    {start active : ℕ} (hh : start+active ≤ a.jobs) (i : Fin active) (w : Fin a.draws)
    {m n : Heap} (mh : read p r ⟨s,ids s,a.first start active⟩ = .ok m)
    (nh : read p r ⟨s,ids s,a.again (start+i.val) w.val 0⟩ = .ok n) (j : Fin a.width) :
    m (i.val*(a.draws*a.width)+w.val*a.width+j.val) = n j.val := by
  obtain ⟨u,hu,hu'⟩ := initial_read hp ha (Fin.pos i) hh
  obtain ⟨v,hv,hv'⟩ := retry_read hp ha (show start+i.val < a.jobs by omega)
    w.isLt (show 0 < 128 by decide)
  rw [Except.ok.inj (mh.symm.trans hu),Except.ok.inj (nh.symm.trans hv),hu',hv']

theorem in_range (hr : r ≤ 64) (ha : a.Fits (limit r s)) (i : Fin a.jobs)
    (w : Fin a.draws) (t : Fin 128) (j : Fin a.width) :
    a.address i w t+j.val < 2^64 ∧
    i.val*a.draws+w.val < 2^64 ∧ t.val*a.width < 2^64 := by
  have he := last_bound ha i.isLt w.isLt t.isLt
  have hn := fits64 hr s
  have hu : 0 < a.stride := Nat.mul_pos (by decide) ha.1
  have hwi := Nat.le_mul_of_pos_right (i.val*a.draws+w.val) hu
  unfold address at *
  omega

#print axioms initial_read
#print axioms retry_read
#print axioms stable
#print axioms in_range
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
