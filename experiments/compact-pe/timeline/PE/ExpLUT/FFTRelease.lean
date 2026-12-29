import PE.ExpLUT.FFTOpen

/-! # Publishing one row with both boundary conditions -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

variable {op : Node}

def EndSpec (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (inv : Bool) (op : Node) :=
  ∀ {e : Env} {s : Bank D} {g : Shape} {x : Mem D}, Bounds D p e r R v →
    2^R ≤ span p → 3 ≤ g.e → g.e+3 ≤ R → s "U" 0 = 1 →
    s "spread" 0 = ↑g.e → Has (s "X") 0 (2^R) x → ∀ (c : Plane) (y : Mem D),
      ∃ t, Runs D κ p e op s t ∧ Stable s t ∧ t "outside" = s "outside" ∧
        Has (t "X") 0 (2^R) (endData R inv g c y x)

theorem release_run (h : Bounds D p e r R v) (q : Ready s r R)
    (hd : d ≤ r) (word : s "spread" 0 = ↑d) (hx : Saved side s (2^R) x)
    (hy : Has (s "X") 0 (2^R) y) :
    ∃ t, Runs D κ p e (release side) s t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧
      Saved side t (2^R) (if d = 3 then x else y) := by
  let u := put s "tmp" 0 (↑(3 : ℕ))
  let a := put u "tmp" 0 (u "spread" 0 - u "tmp" 0)
  have ru : Runs D κ p e (constant "tmp" 3) s u :=
    constant_run h.k q.unit (by decide) (by decide) (value := 3) rfl
  have ra : Runs D κ p e (sub (ptr "tmp") (ptr "spread") (ptr "tmp")) u a :=
    Runs.sub h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have fa : Preserves s a ["tmp"] :=
    (put_frame s "tmp" 0 (↑(3 : ℕ))).again (put_frame _ _ _ _)
  have eq : a "tmp" 0 = 0 ↔ d = 3 := by
    have val : a "tmp" 0 = (↑d : ZMod D.q) - ↑(3 : ℕ) := by simp [a,u,put,word]
    rw [val,sub_eq_zero]
    exact cast_eq (hd.trans_lt h.level_small) (h.first.trans_lt h.level_small)
  obtain ⟨t,rt,ft,xt⟩ := mux_run (κ := κ) (s := a) (flag := "tmp") (yes := "X") h
    (channel_in side) (by decide) (by decide) (channel_in side) (by cases side <;> decide)
    (x := y) (by rw [fa _ (by decide)]; exact hy)
    (y := x) (by rw [fa _ (by cases side <;> decide)]; exact hx)
  have f := fa.chain ft
  refine ⟨t,.cons ru (.cons ra (.cons rt .nil)),q.same (f _ (by cases side <;> decide))
    (f _ (by cases side <;> decide)) (f _ (by cases side <;> decide)),
    f _ (by cases side <;> decide),?_⟩
  simp only [eq] at xt
  split_ifs at xt ⊢ <;> exact xt

theorem round_run (ending : EndSpec D κ p r R v inv op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hi : i < limit r)
    (tick : e "epoch" = i) (matchRow : code r inv i = ⟨g.e,j⟩)
    (q : Ready s r R) (hx : Saved side s (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (roundNode inv side op) s t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧
      Saved side t (2^R) (pulse R inv g j x c y) := by
  obtain ⟨a,ra,qa,ha,ka⟩ := fetch_run (κ := κ) inv h alloc hi tick q
  have live0 := code_ok h.first inv i
  rw [matchRow] at ha live0
  have xa : Saved side a (2^R) x := by unfold Saved; rw [ka]; exact hx
  obtain ⟨b,rb,fb,xb,yb⟩ := openRow_run (κ := κ) inv h alloc qa.unit live0 ha xa c y
  have hd : g.e ≤ r := live0.2.1
  have hb := ha.next fb
  let data := merged R inv g j x c y
  obtain ⟨u,ru,fu,ku,xu⟩ := ending h alloc live0.1 (by have := h.depth; omega)
    (qa.next fb).unit hb.d xb data.1.1 data.2
  have yu : Has (u "outside") 0 (2^R) data.1.2 := by rw [ku]; exact yb
  have ff := fb.trans fu
  obtain ⟨w,rw',fw,xw⟩ := chooseLast_run (κ := κ) h (qa.next ff).unit live0
    (ha.next ff) xu yu
  have f := ff.trans fw
  have orig : Saved side w (2^R) x := by unfold Saved; rw [f.keep]; exact xa
  obtain ⟨t,rt,qt,kt,xt⟩ := release_run (κ := κ) (d := g.e) h (qa.next f)
    hd (ha.next f).d orig xw
  exact ⟨t,.cons ra (.cons rb (.cons ru (.cons rw' (.cons rt .nil)))),qt,
    kt.trans ((f.keep _).trans (ka _)),xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
