import PE.Impl.RingBTVW.FamilySetupDegree
import PE.Impl.RingBTVW.FamilyHonestCost

/-! Tight charged cost of the RingBTVW Setup implementation with its public parameter header. -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Algo
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem literal_program_degree {k d} (i j : Fin k) {f : ℕ → ℕ} (h : PolyCost f d) :
    PolyCost (fun n => (natP i j (f n)).size) d := by
  have g := ((PolyCost.const 195).mul h).add (PolyCost.const 36)
  simpa only [Nat.zero_add,Nat.max_zero] using
    g.mono (f := fun n => (natP i j (f n)).size) (fun n => size_natP_le i j _ _ Nat.lt_two_pow_self)

local macro "states_degree" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible exact ringUpper
  | with_reducible exact widthUpper
  | with_reducible exact digitsUpper
  | with_reducible exact columnsUpper
  | with_reducible apply literal_program_degree
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.pow)

private theorem chainDegree (m j : ℕ) :
    PolyCost (fun n => (chainP (modulusBits n) 6 16 m j).size) 2 := by
  have leaf (v : ℤ) : PolyCost (fun n => (leafP (modulusBits n) 6 v).size) 2 := by
    simp only [leafP,withCount,size_seq]
    apply PolyCost.weaken
    · states_degree
    · decide
  induction m generalizing j with
  | zero => exact leaf _
  | succ m ih =>
    simp only [chainP,size_ifBlank,size_seq]
    have a := leaf ((j : ℤ)-(↑(16 : ℕ) : ℤ))
    have b := ih (j+1)
    apply PolyCost.weaken
    · states_degree
    · decide

theorem sampler_program_degree : PolyCost (fun n => (sampler n).P.size) 2 := by
  change PolyCost (fun n => (cbdP 16 6 (modulusBits n)).size) 2
  simp only [cbdP,size_seq]
  have chain := chainDegree 32 0
  apply PolyCost.weaken
  · states_degree
  · decide

private theorem detDegree :
    PolyCost (fun n => (setupDet (N := degree n) (K := modulusBits n) (k := digits n)).size) 16 := by
  simp only [setupDet,c0P,b1P,size_seq,size_frame]
  apply PolyCost.weaken
  · states_degree
  · decide

theorem setup_states_degree : PolyCost (fun n => ((machines n).setup).states) 16 := by
  change PolyCost (fun n => ((setupP (digit_capacity n) (config n) (sampler n)).toMachineT 94 91 nInS).states) 16
  have cols (n : ℕ) : (Encode.Enum.list (α := Fin (config n).d)).length = columns n := Algo.len_fin _
  have attr (n : ℕ) : (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).Attr)).length = nA := Algo.len_fin _
  simp only [states_toMachineT,card_state,setupP,coinsF,repF,withCount,forN,size_seq,size_frame,
    size_loop,nBj,nRowC,nRowD,Encode.Enum.length_prod,cols,Algo.len_fin,Prog.len_Index,attr]
  have hs := sampler_program_degree
  have hd := detDegree
  apply PolyCost.weaken
  · states_degree
  · decide

theorem internal_setup_degree : PolyCost (fun n => ((machines n).setup).cost) 32 :=
  Machine.polyCost (M := fun n => (machines n).setup) (a := 32) (b := 16) (k := 96) (fun _ => rfl) setup_clock_degree setup_states_degree

theorem public_setup_degree : PolyCost (fun n => ((publicImplementation n).machine .setup).cost) 32 := by
  have header : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame,Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add
      (PolyCost.const 3))).add (PolyCost.const 1)
  exact Machine.polyCost_linearHeader (a := 32) (M := fun n => (implementation n).machine .setup) (k := 96)
    (fun _ => rfl) (PublicHeader.header PUniv params) header internal_setup_degree

theorem public_setup_lower (n : ℕ) : n^32 ≤ ((publicImplementation n).machine .setup).cost := by
  apply (setup_clock_lower n).trans
  change ((implementation n).machine .setup).time ≤ ((Prefix.machine _ _ _).andThenLin _).cost
  exact (Nat.le_add_right ..).trans (Machine.cost_le_andThenLin_right ..)

/-- The charged internal machine before translating the public header. -/
theorem tight_internal_setup : TightCost (fun n => ((machines n).setup).cost)
    (.polynomial 32 (by decide)) := by
  refine ⟨internal_setup_degree.costLe (by decide), fun ε hε => ?_⟩
  filter_upwards [tight_setup_clock.lower ε hε] with n hn
  exact hn.trans (by exact_mod_cast (Nat.le_add_right ((machines n).setup.time) ((machines n).setup.descLen)))

/-- The setup clock, header scan, and canonical table together have tight degree 32. -/
theorem tight_public_setup : TightCost (fun n => ((publicImplementation n).machine .setup).cost)
    (.polynomial 32 (by decide)) := by
  apply TightCost.of_polynomial _ (public_setup_degree.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  rw [one_mul]
  convert (show (n : ℝ)^32 ≤ (((publicImplementation n).machine .setup).cost : ℝ) by
    exact_mod_cast public_setup_lower n) using 1
  norm_num

end AdvancedEncryption.RingBTVW.Family
