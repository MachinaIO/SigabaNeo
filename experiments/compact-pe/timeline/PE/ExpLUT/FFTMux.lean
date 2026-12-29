import PE.ExpLUT.FFTColumn

/-! # Word-controlled moves and data selection on the entire live arena -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds writes_succ writes_current writes_other writes_before writes_frame)

variable {D : Dims} {κ r R v : ℕ} {p : Plan} {e : Env} {s t : Bank D} {x y : Mem D}
  {dst yes no flag : String}

theorem mux_run (h : Bounds D p e r R v) (hd : dst ∈ localNames)
    (hf : flag ∈ localNames) (hy : yes ∈ localNames) (hn : no ∈ localNames)
    (diff : flag ≠ dst) (left : Has (s yes) 0 (2^R) x) (right : Has (s no) 0 (2^R) y) :
    ∃ t, Runs D κ p e (mux dst flag yes no) s t ∧ Preserves s t [dst] ∧
      Has (t dst) 0 (2^R) (if s flag 0 = 0 then y else x) := by
  let w : Mem D := fun i => if s flag 0 = 0 then s no i else s yes i
  have base : Sweep.writes s dst 0 w = s := by simp [Sweep.writes]
  have run : Runs D κ p e (mux dst flag yes no)
      (Sweep.writes s dst 0 w) (Sweep.writes s dst (2^R) w) := by
    refine Runs.loop (sz := "F") (v := fun j => Sweep.writes s dst j w) h.f ?_
    intro j hj
    let u := Sweep.writes s dst j w
    let env := bindVar e "c" j
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hj.trans_le (h.toRoom.fits hb)
    have ft : FitsRef D κ p env (ptr flag) := local_fits hf
    have r0 := Runs.sel (s := u) (fit dst hd) ft (fit yes hy) (fit no hn)
    have same (b : String) : u b j = s b j := writes_current j w b
    have ctrl : u flag 0 = s flag 0 := congrFun (writes_other w diff) _
    rw [← writes_succ]
    simpa only [env,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,
      bindVar,ite_true,Nat.zero_add,Nat.one_mul,Nat.add_zero,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,beq_self_eq_true,decide_true,same,ctrl,w] using r0
  rw [base] at run
  refine ⟨_,run,writes_frame _ _,?_⟩
  intro j hj
  rw [zero_add,writes_before w hj]
  by_cases z : s flag 0 = 0
  · simpa [w,z] using right j hj
  · simpa [w,z] using left j hj

theorem entire (x : Mem D) (m : ℕ) : Has x 0 m x := fun i _ => by rw [zero_add]

theorem prefix_of (h : Has x 0 (2^R) y) {z : Mem D} (q : Has y 0 (2^R) z) :
    Has x 0 (2^R) z := by
  intro i hi
  rw [h i hi]
  simpa using q i hi

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
