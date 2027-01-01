import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compare

/-!
# Single-instruction rules for the binary64 filter in decision_first_kernel

Instructions 876 to 963 evaluate `Double.PTX.test` on register words. A lane
step is deterministic, so a binary64 instruction is admitted only when its
result is not an unspecified NaN. That follows from any exact reading of the
result word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor.Double
open SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : SymRegs}

/-- Every listed source word fits a register. -/
def Small : List ℕ → Prop
  | [] => True
  | a :: r => a < 2^64 ∧ Small r

theorem Small.map : ∀ {ws : List ℕ}, Small ws → (ws.map u).map UInt64.toNat = ws
  | [], _ => rfl
  | a :: r, h => by
    rw [List.map_cons,List.map_cons,Small.map h.2,toNat_ofNat_lt h.1]

/-- One ALU instruction on natural-number words. -/
theorem step {o : AluOp} {dst : Reg} {args : List (Src Reg)} {ws : List ℕ} {v : ℕ}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o dst args))
    (hs : sources ρ args = some (ws.map u)) (hb : Small ws) (ha : ws.length = o.arity)
    (hu : o.unspec ws = none) (he : o.apply ws = v) (hv : v < 2^64) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,u v)::ρ) :=
  op h hc hw hi hs (by rw [List.length_map]; exact ha) (by rw [hb.map]; exact hu) (u v)
    (by rw [hb.map,he,toNat_ofNat_lt hv])

theorem round_lt {m : Mode} {ftz : Bool} {x : Ex} {w : ℕ}
    (h : f64.round m ftz false x = some w) : w < 2^64 := by
  have top : f64.maxFin < 2^63 := by decide +kernel
  have sign (neg : Bool) : f64.sign neg ≤ 2^63 := by cases neg <;> decide +kernel
  have inf (neg : Bool) {w : ℕ} (e : f64.inf neg = some w) : w < 2^64 := by
    obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact FloatLib.Floats.Formats.BinaryInterchange.Model.toNatBits_lt_two_pow y
  cases x with
  | nan c =>
    cases c
    · simp [Fmt.round] at h
    · simp only [Fmt.round,ite_true,Option.some.injEq] at h
      subst h
      decide +kernel
  | inf neg => exact inf neg (by simpa [Fmt.round] using h)
  | num neg n d q =>
    have := sign neg
    simp only [Fmt.round] at h
    split_ifs at h <;> first | (cases h; omega) | exact inf neg h

theorem canon_nan : f64.ex false f64.canon = .nan false := by decide +kernel

theorem canon_lt : f64.canon < 2^64 := by decide +kernel

theorem alu_canon {o : Arith} {m : Mode} {ws : List ℕ}
    (e : f64.round m false false (o.eval m (ws.map (f64.ex false))) = none) :
    (PTX.alu o m).apply ws = f64.canon := by
  simp [PTX.alu,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e]

theorem alu_lt (o : Arith) (m : Mode) (ws : List ℕ) : (PTX.alu o m).apply ws < 2^64 := by
  cases e : f64.round m false false (o.eval m (ws.map (f64.ex false))) with
  | some w => rw [(evaluated e).1]; exact round_lt e
  | none => rw [alu_canon e]; exact canon_lt

/-- A result with an exact reading is not an unspecified NaN. -/
theorem alu_defined {o : Arith} {m : Mode} {ws : List ℕ} {neg : Bool} {x : ℝ}
    (h : Represents neg ((PTX.alu o m).apply ws) x) : (PTX.alu o m).unspec ws = none := by
  cases e : f64.round m false false (o.eval m (ws.map (f64.ex false))) with
  | some w => exact (evaluated e).2
  | none =>
    obtain ⟨_,_,k,_⟩ := h
    rw [alu_canon e,canon_nan] at k
    cases k

/-- The conversion of an unsigned integer register to binary64. -/
abbrev toDouble (w : ℕ) : AluOp := .fcvt (.int w false) f64 1 1 .rn false false false

theorem cvt_lt (w n : ℕ) : cvt w n < 2^64 := by
  cases e : f64.round .rn (cvtFtz false f64) false ((CvtSrc.int w false).ex false n) with
  | some v =>
    have : cvt w n = v := by
      simp [PTX.cvt,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e]
    rw [this]
    exact round_lt e
  | none =>
    have : cvt w n = f64.canon := by
      simp [PTX.cvt,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e]
    rw [this]
    exact canon_lt

theorem cvt_defined {w n : ℕ} {neg : Bool} {x : ℝ} (h : Represents neg (cvt w n) x) :
    (toDouble w).unspec [n] = none := by
  cases e : f64.round .rn (cvtFtz false f64) false ((CvtSrc.int w false).ex false n) with
  | some v => simp [AluOp.unspec,AluOp.lanes,show List.range 1 = [0] by rfl,e]
  | none =>
    have : cvt w n = f64.canon := by
      simp [PTX.cvt,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e]
    obtain ⟨_,_,k,_⟩ := h
    rw [this,canon_nan] at k
    cases k

/-- The word is a finite binary64 number or zero, not an infinity or a NaN. -/
def Exact (w : ℕ) : Prop := ∃ (neg : Bool) (x : ℝ), Represents neg w x

/-- One binary64 arithmetic instruction whose result has an exact reading. -/
theorem flt {o : Arith} {m : Mode} {dst : Reg} {args : List (Src Reg)} {ws : List ℕ} {v : ℕ}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hr : Exact v) (he : (PTX.alu o m).apply ws = v)
    (hi : C[pc]? = some (none,.alu (PTX.alu o m) dst args))
    (hs : sources ρ args = some (ws.map u)) (hb : Small ws) (ha : ws.length = o.arity) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,u v)::ρ) := by
  obtain ⟨_,_,hr⟩ := hr
  exact step h hc hw hi hs hb ha (alu_defined (he ▸ hr)) he (he ▸ alu_lt o m ws)

/-- Registers below 758 are untouched by instructions 876 to 963. -/
def Frame (σ ρ : SymRegs) := ∀ r v, r < 758 → look ρ r = some v → look σ r = some v

theorem Frame.nil (ρ : SymRegs) : Frame ρ ρ := fun _ _ _ h => h

theorem Frame.cons {d : ℕ} {w : UInt64} (hd : 758 ≤ d) (h : Frame σ ρ) :
    Frame ((d,w)::σ) ρ := by
  intro r v hr k
  have ne : Nat.beq d r = false := by
    cases e : Nat.beq d r
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [look,ne]
  exact h r v hr k

theorem look_mem : ∀ {ρ : SymRegs} {r : ℕ} {v : UInt64}, look ρ r = some v → ∃ a ∈ ρ, a.1 = r
  | [], _, _, h => by cases h
  | (a,x) :: rest, r, v, h => by
    unfold look at h
    cases e : Nat.beq a r <;> rw [e] at h
    · obtain ⟨b,hb,k⟩ := look_mem h
      exact ⟨b,List.mem_cons_of_mem _ hb,k⟩
    · exact ⟨(a,x),List.mem_cons_self,Nat.eq_of_beq_eq_true e⟩

/-- Keep the listed live registers and the untouched low registers. -/
theorem prune {y : Thread} (hy : Abs y pc σ) (live : SymRegs) (hl : Live σ live)
    (hf : Frame σ ρ) (hρ : ∀ a ∈ ρ, a.1 < 758) : Abs y pc (live ++ ρ) := by
  refine hy.sub ?_
  induction live with
  | nil =>
    intro r v k
    obtain ⟨a,ha,rfl⟩ := look_mem k
    exact hf _ v (hρ a ha) k
  | cons a rest ih =>
    obtain ⟨b,x⟩ := a
    intro r v k
    change look ((b,x)::(rest ++ ρ)) r = some v at k
    unfold look at k
    cases e : Nat.beq b r <;> rw [e] at k
    · exact ih hl.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      exact hl.1

/-- The double `2^26` that scales both bounds before the prefix comparison. -/
theorem scaleWord : cvt 64 (2^(26+0)) = 4724276009111650304 := by decide +kernel

theorem fsetp_lt (r : Rel) (a b : ℕ) : (AluOp.fsetp r f64 false 1).apply [a,b] < 2^64 := by
  rw [AluOp.apply]
  split <;> decide

theorem fsetp_bit (r : Rel) (a b : ℕ) (h : (AluOp.fsetp r f64 false 1).apply [a,b] ≠ 1) :
    (AluOp.fsetp r f64 false 1).apply [a,b] = 0 := by
  rw [AluOp.apply] at h ⊢
  split at h
  · exact (h rfl).elim
  · rw [ite_eq_right ‹_›]

/-- Discharge `Frame` for a register list built by instructions 876 to 963. -/
macro "fp_frame" : tactic =>
  `(tactic| repeat (first | exact Frame.nil _ | refine Frame.cons (by decide) ?_))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
