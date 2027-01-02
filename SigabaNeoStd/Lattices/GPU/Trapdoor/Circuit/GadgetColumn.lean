import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.GadgetStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSequence

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget StreamDraw
variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p} {j n : ℕ}
  {v : ℕ → ℕ} {t : WordTape} {a : State p C}

def generate (p : Plan) (i : ℕ) (a : State p C) :=
  StreamDraw.sample p i (coins p a) (position p a)
    (numerator p i (current p a) (height p a))

theorem generate_eq (h : s.Valid) (ha : a.bits r = state s j v t) (hj : j < 2^38) :
    (generate p s.i a).bits r = answer (s.digit t j) := by
  obtain ⟨e,g,l,_,w⟩ := unpack ha
  exact sample_digit h w (Word.scalar l hj)
    (numerator_eq (Word.scalar e h.v) (Word.scalar g h.height))

/-- One sampled digit and one remaining column per stage. A guard
discards the entire result on failure, including already written digits. -/
def run (p : Plan) : ℕ → {C : Context} → ℕ → ℕ → State p C → Output p C
  | 0,_,_,_,a => publish p a
  | n+1,_,i,u,a =>
    a.share (.constant 0 0) fun b _ ↦
      b.share (generate p i b) fun c y ↦
        Word.choose ((success y).and (allowed p i (digit y)))
          (run p n (i+1) (scaleAfter p i u) (update p i u c y)) (blank p)

theorem run_eq (ha : a.bits r = state s j v t) (hj : j < 2^38)
    (hz : s.height < 2^128) (hn : s.i+n = p.digits) (h : 0 < n → s.Valid) :
    (run p n s.i s.scale a).bits r = output p (Stage.run t n s j v) := by
  induction n generalizing C s j v with
  | zero => exact publish_eq ha hz
  | succ n ih =>
    have hs := h (Nat.succ_pos _)
    rw [run]
    apply Word.share_eq
    intro D d b _ hb _
    rw [ha] at hb
    apply Word.share_eq
    intro E e c y hc hy
    rw [hb] at hc
    rw [generate_eq hs hb hj] at hy
    rw [Word.bits_choose,Flag.test_and,Stage.run]
    cases hd : s.digit t j with
    | none =>
      rw [hd,answer] at hy
      have stop : (success y).test e = false := by
        rw [success,Word.asFlag_eq (v:=false) (by rw [Word.upper,Word.bits_slice,hy];rfl)]
      rw [stop,Bool.false_and,ite_eq_right (by decide),blank_eq]
    | some q =>
      rw [hd] at hy
      obtain ⟨val,pos⟩ := hs.digit_bounds hd
      obtain ⟨yes,num,_⟩ := projections hy val pos
      rw [yes,Bool.true_and]
      have eq := allowed_eq s num
      by_cases ok : s.allowed q.value
      · rw [ite_eq_left (eq.mpr ok)]
        simp only [ite_eq_left ok]
        have recRun := ih (update_eq hs hc hy val) pos (hs.next_height _)
          (by rw [Stage.next_i];omega) (fun l ↦ hs.next_stage (by omega) _)
        rw [Stage.next_i,← scale_eq] at recRun
        exact recRun
      · rw [ite_eq_right (mt eq.mp ok),blank_eq]
        simp [ok]

theorem result_lt (hv : ∀ i, v i < 2^64) (hn : s.i+n = p.digits) (h : 0 < n → s.Valid)
    {out : ℕ → ℕ} (ho : Stage.run t n s j v = some out) : ∀ i, out i < 2^64 := by
  induction n generalizing s j v with
  | zero =>
    rw [Stage.run,Plan.publish] at ho
    split at ho
    · cases ho
      intro i
      rw [Function.update_apply]
      split
      · exact Nat.mod_lt _ (by decide)
      · exact hv _
    · contradiction
  | succ n ih =>
    have hs := h (Nat.succ_pos _)
    rw [Stage.run] at ho
    cases hd : s.digit t j with
    | none => simp [hd] at ho
    | some q =>
      simp only [hd] at ho
      split at ho
      · refine ih ?_ (by rw [Stage.next_i];omega) (fun _ ↦ hs.next_stage (by omega) _) ho
        intro i
        rw [Stage.save]
        split
        · exact hv _
        rw [Function.update_apply]
        split
        · exact (hs.digit_bounds hd).1
        · exact hv _
      · contradiction

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
