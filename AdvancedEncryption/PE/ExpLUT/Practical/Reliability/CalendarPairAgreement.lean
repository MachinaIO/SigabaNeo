import PE.ExpLUT.Practical.Reliability.CalendarPairLoop

/-! Recover the exact paired result or logical exhaustion for every active lane after the initial strided read, independently of its new slot after compaction. -/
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
namespace Gadget
open Twin
set_option maxRecDepth 3100
variable {r j : ℕ} {p : Provider} {ids : Ids} {z : Buffers r}

theorem run_eq (hp : Realizes p ids z) (ha : (region j).Fits (limit r .key))
    (i : Twin.Lane) (v : Compact.R calendar) (next : Route) (fuel : ℕ)
    {m : Heap} {lane u w : ℕ} (hu : u < 128) (hw : w < 128)
    (past : Past (stage z .key) v j i u) (hm : live (stage z .key) j i m lane u w) :
    run p ids r j i v next fuel m lane u w =
      some (Batch.single (process (stage z .key) v j i) fuel (u,w)) := by
  induction fuel generalizing m lane u w with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hc,he,hs⟩ := response _ v j i (extent z ha) hu hw past hm
    rw [run,Batch.single,← he]
    cases hk : kernel v i m lane with
    | arithmetic => rw [hk] at hc; exact (by decide : ¬3 ≤ 2) hc |>.elim
    | done a b => rfl
    | one =>
      dsimp only [action]
      split
      · rename_i h
        rw [ended _ _ _ _ _ _ _ (Or.inl h)]
      · rename_i h
        obtain ⟨d,hd,hd'⟩ := refreshed hp ha hm (next n lane) 0 (lt_of_not_ge h)
        simp only [ite_true,zero_ne_one,ite_false] at hd'
        rw [hd,Option.bind_some]
        exact ih (by omega) hw (hs hk) hd'
    | two =>
      dsimp only [action]
      split
      · rename_i h
        rw [ended _ _ _ _ _ _ _ (Or.inr h)]
      · rename_i h
        obtain ⟨d,hd,hd'⟩ := refreshed hp ha hm (next n lane) 1 (lt_of_not_ge h)
        simp only [ite_true,one_ne_zero,ite_false] at hd'
        rw [hd,Option.bind_some]
        exact ih hu (by omega) past hd'

theorem starting (hp : Realizes p ids z) (ha : (region j).Fits (limit r .key))
    (v : Compact.R calendar) {start count : ℕ}
    (hc : 0 < count) (hs : start+count ≤ lanes) :
    ∃ m, read p r ⟨.key,ids .key,(region j).first start count⟩ = .ok m ∧
      ∀ (k : Fin count) (i : Twin.Lane), start+k.val = (rank i).val →
      ∀ next, run p ids r j i v next 256 m k 0 0 =
        some (both (stage z .key) v j i) := by
  obtain ⟨m,hr,hm⟩ := Region.initialize_tile hp ha hc hs
  refine ⟨m,hr,fun k i hi next => ?_⟩
  have hd := hm k
  rw [hi] at hd
  have he : Region.pairTimes 0 0 = fun _ => (0,0) := by funext a; simp [Region.pairTimes]
  have hl : live (stage z .key) j i m k 0 0 := by rw [live,he]; exact hd
  rw [run_eq hp ha i v next 256 (by decide) (by decide) (begin _ _ _ _) hl,Twin.run]

#print axioms run_eq
#print axioms starting
end Gadget
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
