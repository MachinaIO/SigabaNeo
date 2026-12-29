import PE.ExpLUT.FFTMux
import PE.ExpLUT.FFTPlace

/-! # Routing with a bit index stored in one word -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordWire
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open FlatPack.Wire (scratch)
open Sweep (Bounds transfer transfer_run constant constant_run)
open Sweep.Router (At Context)
open Timeline (mux mux_run entire)

variable {D : Dims} {κ r R v i j d : ℕ} {p : Plan} {e : Env} {s t : Bank D} {x : Mem D}

def effect (R d : ℕ) (x : Mem D) : Action → Mem D
  | .pad b => FlatPack.keep R d b x
  | .gate op => CoeffFFT.tab (2^R) 0 (BitStage.stage op d (fun _ => true) x)

theorem action_run (op : Action) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (ix : e "probe" = i) (hi : i < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (action "probe" op) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (effect R i x op) := by
  have a : At κ e "probe" i := ⟨ix,by intro j; simp [Size.eval,bindVar,ix]⟩
  have b : Context D p e R := ⟨h.toRoom,alloc,h.space⟩
  cases op with
  | pad bit => exact Sweep.Router.pad_run bit b hu a hx
  | gate op =>
    exact Sweep.Router.wire_run (γ := none) op b hu a hi
      (by simp [Sweep.Router.Stable]) hx

def changes := "high" :: "tmp" :: scratch

theorem trial_run (op : Action) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d < R)
    (ix : e "probe" = i) (hi : i < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (trial op) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (if d = i then effect R d x op else x) := by
  obtain ⟨a,ra,fa,xa⟩ := transfer_run (κ := κ) (toBuf := "high") (fromBuf := "X")
    h s (by decide) (by decide)
  obtain ⟨b,rb,fb,xb⟩ := action_run (κ := κ) (s := a) op h alloc
    (by rw [fa _ (by decide),hu]) ix hi (x := x) (by rw [fa _ (by decide)]; exact hx)
  have frame := fa.chain fb
  let c := put b "tmp" 0 (↑i)
  have rc : Runs D κ p e (constant "tmp" "probe") b c :=
    constant_run h.k (by rw [frame _ (by decide),hu]) (by decide) (by decide) ix
  let u := put c "tmp" 0 (c "tmp" 0 - c "mid" 0)
  have ru : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "mid")) c u :=
    Runs.sub h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have fu : Preserves b u ["tmp"] := (put_frame b "tmp" 0 i).again (put_frame _ _ _ _)
  have eq : u "tmp" 0 = 0 ↔ d = i := by
    have val : u "tmp" 0 = (i : ZMod D.q) - d := by
      simp [u,c,put,frame "mid" (by decide),word]
    rw [val,sub_eq_zero]
    have lt := lt_trans (Nat.lt_two_pow_self (n := R)) h.space
    constructor
    · intro w
      have := congrArg ZMod.val w
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans lt),
        Nat.mod_eq_of_lt (hd.trans lt)] at this
      exact this.symm
    · intro w; rw [w]
  have orig : Has (u "high") 0 (2^R) x := by
    rw [fu _ (by decide),fb _ (by decide)]
    exact Timeline.prefix_of xa hx
  obtain ⟨t,rt,ft,xt⟩ := mux_run (κ := κ) (dst := "X") (flag := "tmp") (no := "X")
    h (by decide) (by decide) (by decide) (by decide) (by decide) orig
    (y := effect R i x op) (by rw [fu _ (by decide)]; exact xb)
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons ru (.cons rt .nil)))),
    ((frame.chain fu).chain ft).more (by simp [changes,scratch]),?_⟩
  by_cases hit : d = i
  · rw [ite_eq_left (eq.mpr hit)] at xt
    rwa [ite_eq_left hit,hit]
  · rw [ite_eq_right (mt eq.mp hit)] at xt
    rwa [ite_eq_right hit]

theorem runs (op : Action) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d < R)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node op) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (effect R d x op) := by
  let I (i : ℕ) (w : Bank D) := Preserves s w changes ∧
    Has (w "X") 0 (2^R) (if d < i then effect R d x op else x)
  have init : I 0 s := ⟨fun _ _ => rfl,by rw [ite_eq_right (by omega)]; exact hx⟩
  obtain ⟨t,rt,ft,xt⟩ := Runs.loop_inv (I := I) (sz := "lgF") (i := "probe")
    (body := trial op) (κ := κ) h.address init (by
      rintro j hj v ⟨fv,xv⟩
      obtain ⟨w,rw',fw,xw⟩ := trial_run (κ := κ) op (h.bind "probe" j) alloc
        (by rw [fv _ (by decide),hu]) (d := d) (by rw [fv _ (by decide),word]) hd
        (by simp [bindVar]) hj xv
      refine ⟨w,rw',fv.again fw,?_⟩
      split_ifs at xw ⊢ <;> first | exact xw | omega)
  exact ⟨t,rt,ft,by rwa [ite_eq_left hd] at xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordWire
