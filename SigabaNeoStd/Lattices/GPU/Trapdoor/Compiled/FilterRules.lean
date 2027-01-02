import SigabaNeoStd.Lattices.GPU.Trapdoor.Compare
import SigabaNeoStd.GPU.PTX.Block.Complete
import SigabaNeoStd.GPU.PTX.Block.Integer

/-! # Defined binary64 operations on the four filter paths -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000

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

/-- The word is a finite binary64 number or zero, not an infinity or a NaN. -/
def RealWord (w : ℕ) : Prop := ∃ (neg : Bool) (x : ℝ), Represents neg w x


theorem RealWord.defined {o : Arith} {m : Mode} {xs : List ℕ}
    (h : RealWord ((PTX.alu o m).apply xs)) : (PTX.alu o m).unspec xs = none := by
  obtain ⟨_,_,v⟩ := h
  exact alu_defined v

theorem fromDefined {b a : ℕ} {m : Mode} {sg neg : Bool} {x : ℝ}
    (h : Represents neg ((AluOp.fcvt (.int b sg) f64 1 1 m false false false).apply [a]) x) :
    (AluOp.fcvt (.int b sg) f64 1 1 m false false false).unspec [a] = none := by
  cases e : f64.round m (cvtFtz false f64) false ((CvtSrc.int b sg).ex false a) with
  | some v => simp [AluOp.unspec,AluOp.lanes,show List.range 1 = [0] by rfl,e]
  | none =>
    obtain ⟨_,_,q,_⟩ := h
    simp [AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e,canon_nan] at q

theorem cvt_defined {w n : ℕ} {neg : Bool} {x : ℝ} (h : Represents neg (cvt w n) x) :
    (toDouble w).unspec [n] = none := fromDefined h

/-- The double `2^26` that scales both bounds before the prefix comparison. -/
theorem factorZero : cvt 64 (2^(26+0)) = 4724276009111650304 := by decide +kernel

theorem fsetp_lt (r : Rel) (a b : ℕ) : (AluOp.fsetp r f64 false 1).apply [a,b] < 2^64 := by
  rw [AluOp.apply]
  split <;> decide

theorem fsetp_bit (r : Rel) (a b : ℕ) (h : (AluOp.fsetp r f64 false 1).apply [a,b] ≠ 1) :
    (AluOp.fsetp r f64 false 1).apply [a,b] = 0 := by
  rw [AluOp.apply] at h ⊢
  split at h
  · exact (h rfl).elim
  · rw [ite_eq_right ‹_›]

theorem flag_test (r : Rel) (a b : ℕ) :
    taken ((AluOp.fsetp r f64 false 1).apply [a,b]) =
      decide ((AluOp.fsetp r f64 false 1).apply [a,b] = 1) := by
  rw [AluOp.apply]
  split <;> rfl


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
