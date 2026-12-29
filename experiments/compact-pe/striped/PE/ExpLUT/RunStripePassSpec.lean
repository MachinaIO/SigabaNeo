import PE.ExpLUT.RunStripeLanes
import PE.ExpLUT.RunStripeSlide

/-! # Interfaces for the padded transforms and the final fold -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s t : Bank D}

theorem period_lt_span (p : Plan) : p.P < span p :=
  lt_mul_of_one_lt_right p.P_pos (by have := p.B_pos; unfold Plan.T; omega)

theorem chunks_fit (p : Plan) : p.T*p.m ≤ span p := by
  rw [span,mul_comm p.P]
  exact Nat.mul_le_mul_left _ (by unfold Plan.P Plan.M; omega)

theorem span_degree (p : Plan) : span p = 8*(p.B*p.m) := by
  unfold span Plan.P Plan.M Plan.T
  ring

theorem step_fit (p : Plan) {k : ℕ} (hk : k < p.T) : k*p.step < span p :=
  (p.shift_lt hk).trans (period_lt_span p)

theorem shift_fit (p : Plan) {j : ℕ} (hj : j < p.T) : j*p.m < span p :=
  (Nat.mul_lt_mul_of_pos_right hj p.m_pos).trans_le (chunks_fit p)

def constants := ["O","period","mid","block","stride","outside","high","tail"]

structure Fixed (p : Plan) (s : Bank D) : Prop where
  zero : s "O" 0 = 0
  period : s "period" 0 = p.P
  mid : s "mid" 0 = p.M
  block : s "block" 0 = p.m
  stride : s "stride" 0 = p.step
  outside : ∀ j < span p, s "outside" j = if j < p.P then 0 else 1
  high : ∀ j < span p, s "high" j = if j < p.M then 0 else 1
  tail : ∀ j < span p, s "tail" j = if j < p.m then 0 else 1

theorem Configured.fixed (h : Configured p s t) : Fixed p t :=
  ⟨h.zero,h.period,h.mid,h.block,h.stride,h.outside,h.high,h.tail⟩

theorem Fixed.keep (h : Fixed p s) (eq : ∀ b ∈ constants, t b = s b) : Fixed p t := by
  constructor
  · rw [eq _ (by decide),h.zero]
  · rw [eq _ (by decide),h.period]
  · rw [eq _ (by decide),h.mid]
  · rw [eq _ (by decide),h.block]
  · rw [eq _ (by decide),h.stride]
  · rw [eq _ (by decide)]; exact h.outside
  · rw [eq _ (by decide)]; exact h.high
  · rw [eq _ (by decide)]; exact h.tail

def Origin (p : Plan) (s : Bank D) (inv : Bool) (rows : Rows D) : Prop :=
  if inv then Holds p s "table" rows
  else ∃ x : Mem D, rows = chunk p x ∧
    ∀ i < span p, s "input" i = if i < p.B*p.m then x i else 0

theorem Origin.keep {inv : Bool} {rows : Rows D} (h : Origin p s inv rows)
    (he : if inv then t "table" = s "table" else t "input" = s "input") :
    Origin p t inv rows := by
  cases inv
  · change t "input" = s "input" at he
    obtain ⟨x,hx,hin⟩ := (show ∃ x : Mem D, rows = chunk p x ∧
      ∀ i < span p, s "input" i = if i < p.B*p.m then x i else 0 from h)
    exact ⟨x,hx,fun i hi => (congrFun he i).trans (hin i hi)⟩
  · change t "table" = s "table" at he
    change Holds p s "table" rows at h
    exact fun f hf i hi => (congrFun he _).trans (h f hf i hi)

def FeedSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {inv : Bool} {rows : Rows D},
    Params D p e → Fixed p s → Origin p s inv rows → e "j" < p.T →
    s "pos" 0 = ↑(e "j"*p.m) →
    ∃ t, Runs D κ p e (Slots.feedRow inv) s t ∧
      Preserves s t ["part","tmp","test","row"] ∧
        ∀ i < span p, t "row" i = if i < p.P then rows (e "j") i else 0

def rowWork := ["part","tmp","test","row","sum","direct","wrap","pos"]

def RotateSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {inv : Bool} {rows : Rows D},
    Params D p e → Fixed p s → Origin p s inv rows → e "j" < p.T → e "k" < p.T →
    s "pos" 0 = ↑(e "j"*p.m) → s "twiddle" 0 = ↑(e "k"*p.step) →
    s "other" 0 = ↑(p.P - e "k"*p.step) →
    (∀ i < span p, s "sum" i = if i < p.P then horner p inv rows (e "k") (e "j") i else 0) →
    ∃ t, Runs D κ p e (Slots.rotateRow inv) s t ∧ Preserves s t rowWork ∧
      t "pos" 0 = ↑((e "j"+1)*p.m) ∧
      ∀ i < span p, t "sum" i =
        if i < p.P then horner p inv rows (e "k") (e "j"+1) i else 0

def SaveSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {x : Mem D},
    Params D p e → Fixed p s → e "k" < p.T → s "target" 0 = ↑(e "k"*p.m) →
    (∀ i < p.P, s "sum" i = x i) →
    ∃ t, Runs D κ p e (Slots.saveRow true) s t ∧
      Preserves s t ["part","tmp","test","row","spread","target"] ∧
      t "target" 0 = ↑((e "k"+1)*p.m) ∧
      ∀ i < span p, t "spread" i = s "spread" i +
        (if e "k"*p.m ≤ i ∧ i-e "k"*p.m < p.M then diff p x (i-e "k"*p.m) else 0)

def StageSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D},
    Params D p e → e "k" < p.T →
    ∃ t, Runs D κ p e (Slots.saveRow false) s t ∧ Preserves s t ["table"] ∧
      ∀ f < p.T, ∀ i < p.P, t "table" (i*p.T+f) =
        if f = e "k" then s "sum" i else s "table" (i*p.T+f)

def FoldInputSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} (b : String),
    Params D p e → s "O" 0 = 0 → (b = "PX" ∨ b = "PY") →
    (e "slot"+1)*(2*e "n") ≤ 8*D.N →
    ∃ t, Runs D κ p e (Slots.foldInput b) s t ∧ Preserves s t ["input"] ∧
      ∀ i < span p, t "input" i = if i < e "n" then
        s b (e "slot"*(2*e "n")+i) - s b (e "slot"*(2*e "n")+(e "n"+i)) else 0

def finishNodes : List Node :=
  match Slots.finish with | .seq xs => xs.drop 4 | _ => []

def EmitSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D},
    Params D p e → s "O" 0 = 0 → (e "slot"+1)*(2*e "n") ≤ 8*D.N →
    ∃ t, Runs D κ p e (.seq finishNodes) s t ∧ Preserves s t ["sum","PZ"] ∧
      (∀ i < 2*e "n", t "PZ" (e "slot"*(2*e "n")+i) = if i < e "n" then
        ((2 : ZMod D.q)^(D.K-1))^(p.l+1) * fold3 (e "n") (s "spread") i else 0) ∧
      (∀ i < e "slot"*(2*e "n"), t "PZ" i = s "PZ" i)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
