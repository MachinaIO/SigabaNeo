import PE.ExpLUT.FFTColumn
import PE.ExpLUT.FlatPack
import PE.ExpLUT.ShiftScan

/-!
# Size-indexed address controls

All operations consume a full prefix and keep all banks except for X
and the six temporary banks of a wire. The addressed bit can be any
expression of the enclosing public sizes stable across a cell loop.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatPack FlatPack.Wire FlatFFT CoeffFFT

variable {D : Dims} {κ R d c k : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x : Mem D} {δ γ : Size}

structure Context (D : Dims) (p : Plan) (e : Env) (R : ℕ) : Prop extends Sweep.Room D p e (2^R) where
  alloc : 2^R ≤ span p
  space : 2^R < D.q

theorem Context.bind (h : Context D p e R) (u : String) (j : ℕ)
    (h₁ : u ≠ "K" := by decide) (h₂ : u ≠ "F" := by decide) :
    Context D p (bindVar e u j) R := ⟨h.toRoom.bind _ _ h₁ h₂,h.alloc,h.space⟩

structure At (κ : ℕ) (e : Env) (δ : Size) (d : ℕ) : Prop where
  val : δ.eval κ e = d
  stable : ∀ i, δ.eval κ (bindVar e "c" i) = d

theorem At.inc (a : At κ e δ d) (k : ℕ) : At κ e (δ + .const k) (d+k) :=
  ⟨by simp [Size.eval,a.val],by intro i; simp [Size.eval,a.stable]⟩

theorem Context.bit (h : Context D p e R) (a : At κ e δ d) (hd : d < R) :
    BitStage.ReadyAt D κ p e R d δ := by
  have := h.alloc
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd.le
  exact ⟨h.k,h.f,a.val,a.stable,hd,by omega⟩

theorem plane_run {buf : String} (h : Context D p e R) (hu : s "U" 0 = 1)
    (hb : buf ∈ ["H","Dg"]) (a : At κ e δ d) :
    ∃ t, Runs D κ p e (plane buf δ) s t ∧ Preserves s t ["B",buf] ∧
      Has (t buf) 0 (2^R) (fun i => BitStage.bit (i.testBit d)) := by
  have fit : buf ∈ localNames ∧ buf ≠ "B" ∧ buf ≠ "U" := by
    simp at hb; rcases hb with rfl|rfl <;> decide
  obtain ⟨t,rt,ht⟩ := BitPlanes.run (κ := κ) (p := p) (dst := buf)
    (len := "F") (bit := δ) (d := d) h.k hu h.f h.space (h.toRoom.fits fit.1)
    fit.2.1 fit.2.2 (fun i _ => a.stable i)
  refine ⟨t,rt,ht.frame,fun i hi => (ht.data i hi).trans ?_⟩
  cases hv : i.testBit d <;> simp [BitPlanes.plane,BitPlanes.mask,BitStage.bit,hv]

def maskBit (κ : ℕ) (e : Env) (γ : Option Size) (j : ℕ) :=
  match γ with
  | some a => j.testBit (a.eval κ e)
  | none => true

def Stable (κ : ℕ) (e : Env) (γ : Option Size) :=
  ∀ a, γ = some a → ∀ i, a.eval κ (bindVar e "c" i) = a.eval κ e

theorem mask_run {γ : Option Size} (h : Context D p e R) (hu : s "U" 0 = 1)
    (a : Stable κ e γ) :
    ∃ t, Runs D κ p e (maskNode γ) s t ∧ Preserves s t ["B","Dg"] ∧
      Has (t "Dg") 0 (2^R) (fun i => BitStage.bit (maskBit κ e γ i)) := by
  cases γ with
  | some δ => exact plane_run h hu (by decide) ⟨rfl,a δ rfl⟩
  | none =>
    refine ⟨_,scan_run (s := s) (z := "Dg") .unit h.toRoom (by decide) (by decide)
      (by decide), (writes_frame _ _).more (by simp),?_⟩
    intro i hi
    rw [Nat.zero_add,writes_before _ hi]
    exact hu

theorem wire_run {γ : Option Size} (op : BitStage.Mode)
    (h : Context D p e R) (hu : s "U" 0 = 1) (a : At κ e δ d) (hd : d < R)
    (g : Stable κ e γ) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (wire δ γ op) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (tab (2^R) 0 (BitStage.stage op d (maskBit κ e γ) x)) := by
  obtain ⟨v,rv,fv,hv⟩ := plane_run (buf := "H") h hu (by decide) a
  obtain ⟨w,rw',fw,hw⟩ := mask_run h ((congrFun (fv "U" (by decide)) 0).trans hu) g
  have fx : w "X" = s "X" := (fw "X" (by decide)).trans (fv "X" (by decide))
  obtain ⟨t,rt,ht⟩ := BitStage.runsAt (s := w) op (h.bit a hd) (fx.symm ▸ hx)
    (by rw [fw "H" (by decide)]; exact hv) (gate := maskBit κ e γ) hw
  refine ⟨t,.cons rv (.cons rw' (.cons rt .nil)),((fv.chain fw).chain ht.frame).more ?_,?_⟩
  · simp [scratch,BitStage.changes]
  · intro i hi
    rw [tab_at _ _ hi]
    exact ht.out i hi

theorem control_run (h : Context D p e R) (hu : s "U" 0 = 1)
    (a : At κ e δ d) (b : At κ e γ c) (hd : d < R)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (wire δ (some γ) .route) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (moves R [controlled d c] x) := by
  have stab : Stable κ e (some γ) := by
    intro γ' hγ i
    cases hγ
    rw [b.val,b.stable]
  have out := wire_run (γ := some γ) .route h hu a hd stab hx
  rw [show maskBit κ e (some γ) = (fun i => i.testBit c) by funext i; simp [maskBit,b.val]] at out
  exact out

def trades (reverse : Bool) (d k : ℕ) :=
  let pair := trade d (d+k)
  if reverse then pair.reverse else pair

theorem swapPair_run (reverse : Bool) (h : Context D p e R) (hu : s "U" 0 = 1)
    (a : At κ e δ d) (hd : d+k < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (swapPair reverse δ k) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (moves R (trades reverse d k) x) := by
  have dl : d < R := by omega
  cases reverse
  · obtain ⟨u,ru,fu,xu⟩ := control_run h hu (a.inc k) a hd hx
    obtain ⟨t,rt,ft,xt⟩ := control_run h ((congrFun (fu _ (by decide)) 0).trans hu) a (a.inc k) dl xu
    exact ⟨t,.cons ru (.cons rt .nil),fu.again ft,xt⟩
  · obtain ⟨u,ru,fu,xu⟩ := control_run h hu a (a.inc k) dl hx
    obtain ⟨t,rt,ft,xt⟩ := control_run h ((congrFun (fu _ (by decide)) 0).trans hu) (a.inc k) a hd xu
    exact ⟨t,.cons ru (.cons rt .nil),fu.again ft,xt⟩

theorem pad_run (b : Bool) (h : Context D p e R) (hu : s "U" 0 = 1)
    (a : At κ e δ d) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (pad δ b) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (keep R d b x) := by
  obtain ⟨v,rv,fv,hv⟩ := plane_run (buf := "H") h hu (by decide) a
  let w := writes v "Dg" (2^R) (fun i => v "X" i - v "X" i)
  have rw' : Runs D κ p e (scanTo "Dg" (.sub "X" "X")) v w :=
    scan_run _ h.toRoom (by decide) (by decide) (by decide)
  have ry := scan_run (κ := κ) (s := w) (z := "X") (pick b) h.toRoom
    (by decide) (by decide) (by cases b <;> decide)
  have fw : Preserves v w ["Dg"] := writes_frame _ _
  have fx : w "X" = s "X" := (fw "X" (by decide)).trans (fv "X" (by decide))
  refine ⟨_,.cons rv (.cons rw' (.cons ry .nil)),
    ((fv.chain fw).chain (writes_frame _ _)).more (by simp [scratch]),?_⟩
  intro i hi
  have hz : w "Dg" i = 0 := (writes_before _ hi).trans (sub_self _)
  have hh := hv i hi
  have ha := hx i hi
  rw [zero_add] at hh ha
  rw [zero_add,writes_before _ hi,keep,tab_at _ _ hi]
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  cases b <;> cases hb : i.testBit d <;>
    simp [pick,LaneOp.val,fw "H" (by decide),hh,hb,BitStage.bit,hz,fx,ha]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
