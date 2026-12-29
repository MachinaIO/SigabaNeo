import PE.ExpLUT.FFTChoose

/-! # Run the central transform once, with a bypass for completed leaves. -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree Sweep

variable {D : Dims} {κ r R v z a j i : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {side : Bool} {σ : Shape} {x : Mem D} {op : Node} {f : Shape → Mem D → Mem D}

theorem save_run (h : Bounds D p e r R v) (s : Bank D) (side : Bool) :
    ∃ t, Runs D κ p e (save side) s t ∧ Still side s t ∧
      ∀ j < 2^R, t (channel side) j =
        if s "tmp" 0 = 0 then s (channel side) j else s "X" j := by
  let z := channel side
  let w : Mem D := fun j => if s "tmp" 0 = 0 then s z j else s "X" j
  have base : Sweep.writes s z 0 w = s := by simp [Sweep.writes]
  have run : Runs D κ p e (save side) (Sweep.writes s z 0 w) (Sweep.writes s z (2^R) w) := by
    refine Runs.loop (sz := "F") (v := fun j => Sweep.writes s z j w) h.f ?_
    intro j hj
    let u := Sweep.writes s z j w
    let env := bindVar e "c" j
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hj.trans_le (h.toRoom.fits hb)
    have ft : FitsRef D κ p env (ptr "tmp") := local_fits (by decide)
    have fz := fit z (channel_in side)
    have r0 := Runs.sel (s := u) fz ft (fit "X" (by decide)) fz
    have ht : "tmp" ≠ z := by cases side <;> decide
    rw [← writes_succ]
    simpa only [saveCell,env,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,
      bindVar,ite_true,Nat.zero_add,Nat.one_mul,Nat.add_zero,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,beq_self_eq_true,decide_true,u,writes_current,
      writes_other _ ht,w,z] using r0
  rw [base] at run
  refine ⟨_,run,?_,fun j hj => writes_before w hj⟩
  have hn : channel (!side) ≠ z := by cases side <;> decide
  exact ⟨congrFun (writes_other w (show "U" ≠ z by cases side <;> decide)) 0,
    writes_other _ (by cases side <;> decide),writes_other _ hn⟩

def Adapts (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (op : Node)
    (f : Shape → Mem D → Mem D) : Prop :=
  ∀ {e : Env} {s : Bank D} (σ : Shape) (x : Mem D),
    Bounds D p e r R v → 3 ≤ σ.e → σ.e ≤ r →
    s "spread" 0 = (↑σ.e : ZMod D.q) → s "U" 0 = 1 → Has (s "X") 0 (2^R) x →
    ∃ t, Runs D κ p e op s t ∧ Kept s t ∧ Has (t "X") 0 (2^R) (f σ x)

theorem adapt_run (pays : Adapts D κ p r R v op f) (lo : 3 ≤ σ.e) (small : σ.e ≤ r)
    (h : Bounds D p e r R v) (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (prev : Saved side s (2^R) x) :
    ∃ t, Runs D κ p e (adapt side op) s t ∧ Still side s t ∧
      Saved side t (2^R) (if 4 ≤ σ.e then f σ x else x) := by
  have hi := small.trans_lt h.level_small
  obtain ⟨u,ru,fu,gu⟩ := stageCopy_run (κ := κ) h s side
  have x0 : Has (u "X") 0 (2^R) x := by
    intro j hj
    rw [gu j hj]
    simpa using prev j hj
  obtain ⟨w,rw',fw,gw⟩ := pays σ x h lo small ((congrFun fu.stack _).trans hk) (fu.unit.trans hu) x0
  have k := fu.trans fw
  have first := constant_run (κ := κ) (p := p) (buf := "tmp") (value := 3) h.k (k.unit.trans hu)
    (by decide) (by decide) (show Size.eval κ e 3 = 3 by rfl)
  let w₁ := put w "tmp" 0 (↑(3:ℕ))
  let d := (↑(3:ℕ) : ZMod D.q) - σ.e
  let w₂ := put w₁ "tmp" 0 d
  have t0 : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have diff : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "spread")) w₁ w₂ := by
    convert Runs.sub (s := w₁) h.k t0 t0 (local_fits (b := "spread") (by decide)) using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,w₂,w₁,put,k.stack,hk,d]
  have fk := (k.trans (Kept.temp _ _)).trans (Kept.temp w₁ d)
  have hz : w₂ "tmp" 0 = 0 ↔ σ.e = 3 := by
    simp only [w₂,put,Function.update_self,d,sub_eq_zero]
    constructor
    · intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (lo.trans_lt hi)] at this
      exact this.symm
    · intro eq; rw [eq]
  obtain ⟨t,rt,ft,gt⟩ := save_run (κ := κ) h w₂ side
  refine ⟨t,.cons ru (.cons rw' (.cons first (.cons diff (.cons rt .nil)))),
    ⟨ft.unit.trans fk.unit,ft.stack.trans fk.stack,ft.other.trans (fk.lanes _)⟩,?_⟩
  intro j hj
  rw [zero_add,gt j hj]
  by_cases ok : 4 ≤ σ.e
  · rw [ite_eq_right (mt hz.mp (by omega)),ite_eq_left ok]
    simpa [w₂,w₁,put] using gw j hj
  · have lane : w₂ (channel side) = s (channel side) := fk.lanes side
    rw [ite_eq_left (hz.mpr (by omega)),ite_eq_right ok,lane]
    simpa using prev j hj

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
