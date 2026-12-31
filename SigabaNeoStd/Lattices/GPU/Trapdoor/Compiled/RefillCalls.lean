import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillRoute
import SigabaNeoStd.GPU.PTX.Block.ChoiceContinuation

/-!
# The two cutoff calls after the quick filter
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open PtxSym.Block.Choice
open Arrays (coinAddr lowAddr highAddr region coinWord lowWord highWord six)
variable {L U : ℕ} {v : ℕ → UInt64} {W : WriteSet} {H : Thread → Prop}

def readyUpper (L U : ℕ) (v : ℕ → UInt64) :=
  (932,u (Fixed.word U 6))::(782,u (Fixed.word U 7))::upperInputs L U v

def readyLower (L : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (846,0)::lowerInputs L v

theorem upperCall (hs : Abs s 1123 (readyUpper L U v)) :
    Cutoff.decisionRefill0Call.Input s U 0 := by
  refine ⟨hs.1,hs.2.1,?_,rfl⟩
  intro i hi
  rw [← word_nat U i]
  apply hs.2.2
  interval_cases i <;> rfl

theorem lowerCall (hs : Abs s 2597 (readyLower L v)) :
    Cutoff.decisionRefill1Call.Input s L 0 := by
  refine ⟨hs.1,hs.2.1,?_,rfl⟩
  intro i hi
  rw [← word_nat L i]
  apply hs.2.2
  interval_cases i <;> rfl

theorem returnRegs {z : Thread} {ρ : SymRegs} {i j n : ℕ} (hs : Abs s i ρ)
    (safe : z.fault = false) (pc : z.pc = j)
    (hρ : ρ.all (fun b => decide (b.1 < n ∧ b.1 ≠ 57)) = true)
    (kept : ∀ {r : ℕ}, r < n → r ≠ 57 → z.regs r = s.regs r) :
    Abs z j ρ := by
  refine ⟨safe,pc,fun r w e => ?_⟩
  obtain ⟨b,hb,rfl⟩ := look_mem e
  have h : b.1 < n ∧ b.1 ≠ 57 := of_decide_eq_true ((List.all_eq_true.mp hρ) b hb)
  exact (kept h.1 h.2).trans (hs.2.2 _ w e)

theorem region_free (i : ℕ) (l : Loc) (e : region i l) : ¬stable l := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  exact id

theorem region_ext (i : ℕ) (l : Loc) (e : region i l) : externalByte l := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  trivial

theorem runUpper (hs : Abs s 1122 (route k X f a))
    (rest : ∀ z, Abs z 2578 (lowerInputs (lower X) (checkpoint X (span f a))) →
      Single (machine key draw work k heap) headLane externalByte
        (six lowWord (Fixed.cutoff (upper X f a) 0) M) N z H W)
    (keep : ∀ l, region lowWord l → ¬W l →
      six lowWord (Fixed.cutoff (upper X f a) 0) M l = N l) :
    Single (machine key draw work k heap) headLane externalByte M N s H
      (fun l => region lowWord l ∨ W l) := by
  have hc := Save.code_eq key draw work k heap headLane
  have hw := Save.window_eq key draw work k heap headLane
  obtain ⟨b,p,hb⟩ := straight (R := externalByte) (M := M) (N := M) hs hc hw 1 []
    (readyUpper (lower X) (upper X f a) (checkpoint X (span f a))) rfl
    ⟨congrArg some (Bounds.sumAcc_word (operand X) (span f a) 6),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine Single.before p ((Cutoff.Call.run (R := externalByte) (M := M) (N := M)
    Cutoff.decisionRefill0_call hc (by decide) (upperCall hb)).resume ?_)
  intro z out
  obtain ⟨u,q,hu⟩ := Arrays.lowReturn (region_free lowWord) out
    (hb.2.2 7 (u lowAddr) rfl) (Arrays.holds _ _ M)
    (key := key) (draw := draw) (work := work) (k := k) (heap := heap) (M := M)
  have regs : Abs b 1123 (lowerInputs (lower X) (checkpoint X (span f a))) :=
    hb.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have hz := returnRegs (n := 933) regs hu.safe hu.line rfl (Arrays.lowKept out hu)
  exact Single.seq (Block.Spec.inputs q stable_ext) (rest u hz)
    (fun l _ e => (Arrays.outside _ _ _ l e).symm) keep

theorem runLower (hs : Abs s 2597 (readyLower L v))
    (rest : ∀ z, Abs z 4052 ((846,0)::addresses v) →
      Single (machine key draw work k heap) headLane externalByte
        (six highWord (Fixed.cutoff L 0) M) N z H W)
    (keep : ∀ l, region highWord l → ¬W l →
      six highWord (Fixed.cutoff L 0) M l = N l) :
    Single (machine key draw work k heap) headLane externalByte M N s H
      (fun l => region highWord l ∨ W l) := by
  have hc := Save.code_eq key draw work k heap headLane
  refine (Cutoff.Call.run (R := externalByte) (M := M) (N := M)
    Cutoff.decisionRefill1_call hc (by decide) (lowerCall hs)).resume ?_
  intro z out
  obtain ⟨b,q,hb⟩ := Arrays.highReturn (region_free highWord) out
    (hs.2.2 8 (u highAddr) rfl) (Arrays.holds _ _ M)
    (key := key) (draw := draw) (work := work) (k := k) (heap := heap) (M := M)
  have regs : Abs s 2597 ((846,0)::addresses v) :=
    hs.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have hz := returnRegs (n := 2294) regs hb.safe hb.line rfl (Arrays.highKept out hb)
  exact Single.seq (Block.Spec.inputs q stable_ext) (rest b hz)
    (fun l _ e => (Arrays.outside _ _ _ l e).symm) keep

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
