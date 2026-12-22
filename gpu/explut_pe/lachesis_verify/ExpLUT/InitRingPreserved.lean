import ExpLUT.InitRingResults

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


open Replay LachesisReplayLink
namespace Carry
variable {b : Bool} {p : Dense.Plan} {m u v : Bytes} {steps : Nat} {a : Basis}

/-- The six row groups occupy the prefix ending exactly at the beginning
of the compact payload. Disjointness holds byte by byte. -/
theorem disjoint {i j x : Nat} (front : (prior b p steps m).owns i x) :
    ¬ (after b p steps u).owns j x := by
  intro back
  have first : (prior b p steps m).out =
      ((prior b p steps m).cfg 0).ranges.map (addBase p.ct) :=
    translate (c := (prior b p steps m).cfg 0) p.toLayout .enc steps rfl
  have second : (after b p steps u).out =
      ((after b p steps u).cfg 0).ranges.map (addBase p.ct) :=
    translate (c := (after b p steps u).cfg 0) p.toLayout .enc steps rfl
  unfold Launch.owns at front back
  rw [first] at front
  rw [second] at back
  simp only [Dense.ownsByte,Bool.and_eq_true,List.any_eq_true,List.mem_map,decide_eq_true_eq]
    at front back
  obtain ⟨_,_,⟨r,hr,rfl⟩,hi,_,up⟩ := front
  obtain ⟨_,_,⟨s,hs,rfl⟩,_,lo,_⟩ := back
  change r ∈ (variant (encrypt b) 0 _).ranges at hr
  change s ∈ (variant (companion b) 0 _).ranges at hs
  simp only [Context.ranges,variant,companion,List.mem_singleton] at hs
  subst s
  simp only [Context.ranges,variant,encrypt,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_map,List.mem_range] at hr
  rcases hr with (rfl|rfl|bad)|⟨h,hh,rfl⟩
  all_goals first | contradiction | (cases b <;>
    norm_num [addBase,encrypt,companion,Mode.L,Mode.rows] at hi up lo <;> omega)

theorem retained {i x w : Nat} (front : (prior b p steps m).At u i x w)
    (back : (after b p steps u).Published u v) :
    (prior b p steps m).At v i x w := by
  obtain ⟨hw,st,sn,bytes⟩ := front
  have outside (k : Nat) (hk : k < 8) := back.outside (x+k)
    (fun j _ => disjoint (j := j) (bytes k hk).1)
  refine ⟨hw,Eq.trans ?_ st,Eq.trans ?_ sn,?_⟩
  · exact pack_congr (n := 8) (fun k hk => (outside k hk).1)
  · exact pack_congr (n := 8) (fun k hk => (outside k hk).2)
  intro k hk
  obtain ⟨own,hs,hn⟩ := bytes k hk
  exact ⟨own,(outside k hk).1.trans hs,(outside k hk).2.trans hn⟩

theorem final_prefix (front : WholeGrid (prior b p steps m) u a)
    (back : (after b p steps u).Published u v) :
    WholeGrid (prior b p steps m) v a := by
  intro i hi f hf t ht j hj
  obtain ⟨canonical,addr⟩ := front i hi f hf t ht j hj
  exact ⟨canonical,retained addr back⟩
end Carry

namespace Fixtures
open Carry
variable {b : Bool} {p : Dense.Plan} {m : Bytes} {steps : Nat}

theorem enc_final
    (code : codeReady (encrypt b) (p.kernel .enc))
    (subsequent : codeReady (companion b) (p.kernel .companion))
    (x : Formula.verify (encrypt b) (p.kernel .enc).body.toArray)
    (y : Formula.verify (companion b) (p.kernel .companion).body.toArray)
    (budget : ceiling (encrypt b) ≤ p.fuel)
    (init : Input (encrypt b) p.toLayout steps m)
    (extra : Following b p.toLayout steps m)
    (hw : Cells (prior b p steps m))
    (sup : SuppliedBefore b (basis b) (prior b p steps m).input) :
    let s := (encrypt b).shape steps
    ∃ u v, SegmentRun p s (Dense.stageJobs s .enc) m v ∧
      (prior b p steps m).Published m u ∧ WholeGrid (prior b p steps m) v (basis b) ∧
      (after b p steps u).Published u v ∧ WholeGrid (after b p steps u) v (basis b) ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) := by
  obtain ⟨u,v,run,pub,first,next,second,rest⟩ := enc_pair code subsequent x y budget init extra hw sup
  exact ⟨u,v,run,pub,final_prefix first next,next,second,rest⟩

end Fixtures
end ExpLUT.InitPTX.Ring
