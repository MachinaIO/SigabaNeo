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
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open PtxSym.Block.Choice
open Arrays (coinAddr lowAddr highAddr region coinWord lowWord highWord six)
variable {L U : ℕ} {v : ℕ → UInt64} {W : WriteSet} {H : Thread → Prop}

def readyUpper (σ : Shape) (L U : ℕ) (v : ℕ → UInt64) :=
  (σ.reg 932,u (Fixed.word U 6))::(σ.reg 782,u (Fixed.word U 7))::upperInputs σ L U v

def readyLower (σ : Shape) (L : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (σ.reg 846,0)::lowerInputs σ L v

theorem upperInput (hs : Abs s (σ.pc 1123) (readyUpper σ L U v)) :
    (Refill.upperCall σ).Input s U 0 := by
  shapes σ <;>
  · refine ⟨hs.1,hs.2.1,?_,rfl⟩
    intro i hi
    rw [← word_nat U i]
    apply hs.2.2
    interval_cases i <;> rfl

theorem lowerInput (hs : Abs s (σ.pc 2597) (readyLower σ L v)) :
    (Refill.lowerCall σ).Input s L 0 := by
  shapes σ <;>
  · refine ⟨hs.1,hs.2.1,?_,rfl⟩
    intro i hi
    rw [← word_nat L i]
    apply hs.2.2
    interval_cases i <;> rfl

theorem returnRegs {z : Thread} {ρ : SymRegs} {i j n c : ℕ} (hs : Abs s i ρ)
    (safe : z.fault = false) (pc : z.pc = j)
    (hρ : ρ.all (fun b => decide (b.1 < n ∧ b.1 ≠ c)) = true)
    (kept : ∀ {r : ℕ}, r < n → r ≠ c → z.regs r = s.regs r) :
    Abs z j ρ := by
  refine ⟨safe,pc,fun r w e => ?_⟩
  obtain ⟨b,hb,rfl⟩ := look_mem e
  have h : b.1 < n ∧ b.1 ≠ c := of_decide_eq_true ((List.all_eq_true.mp hρ) b hb)
  exact (kept h.1 h.2).trans (hs.2.2 _ w e)

theorem region_free (i : ℕ) (l : Loc) (e : region i l) : ¬stable l := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  exact id

theorem region_ext (i : ℕ) (l : Loc) (e : region i l) : externalByte l := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  trivial

theorem runUpper (hs : Abs s (σ.pc 1122) (route σ base k X f a))
    (rest : ∀ z, Abs z (σ.pc 2578) (lowerInputs σ (lower base X) (checkpoint σ base X (span f a))) →
      Single (σ.machine base w key draw work k heap) headLane externalByte
        (six lowWord (Fixed.cutoff (upper base X f a) 0) M) N z H W)
    (keep : ∀ l, region lowWord l → ¬W l →
      six lowWord (Fixed.cutoff (upper base X f a) 0) M l = N l) :
    Single (σ.machine base w key draw work k heap) headLane externalByte M N s H
      (fun l => region lowWord l ∨ W l) := by
  shapes σ <;>
  · have hc := Save.code_eq σ base w key draw work k heap headLane
    have hw := Save.window_eq σ base w key draw work k heap headLane
    obtain ⟨b,p,hb⟩ := straight (R := externalByte) (M := M) (N := M) hs hc hw 1 []
      (readyUpper σ (lower base X) (upper base X f a) (checkpoint σ base X (span f a))) rfl
      ⟨congrArg some (Bounds.sumAcc_word (operand base X) (span f a) 6),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    refine Single.before p ((Cutoff.Call.run (R := externalByte) (M := M) (N := M)
      (upperCall_listing σ base w) hc (by decide) (upperInput hb)).resume ?_)
    intro z out
    obtain ⟨u,q,hu⟩ := Arrays.lowReturn (region_free lowWord) out
      (hb.2.2 7 (u lowAddr) rfl) (Arrays.holds _ _ M)
      (width := w) (key := key) (draw := draw) (work := work) (k := k) (heap := heap) (M := M)
    have regs : Abs b (σ.pc 1123) (lowerInputs σ (lower base X) (checkpoint σ base X (span f a))) :=
      hb.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    have hz := returnRegs (n := σ.reg 933) (c := σ.reg 57) regs hu.safe hu.line rfl
      (Arrays.lowKept out hu)
    exact Single.seq (Block.Spec.inputs q stable_ext) (rest u hz)
      (fun l _ e => (Arrays.outside _ _ _ l e).symm) keep

theorem runLower (hs : Abs s (σ.pc 2597) (readyLower σ L v))
    (rest : ∀ z, Abs z (σ.pc 4052) ((σ.reg 846,0)::addresses σ v) →
      Single (σ.machine base w key draw work k heap) headLane externalByte
        (six highWord (Fixed.cutoff L 0) M) N z H W)
    (keep : ∀ l, region highWord l → ¬W l →
      six highWord (Fixed.cutoff L 0) M l = N l) :
    Single (σ.machine base w key draw work k heap) headLane externalByte M N s H
      (fun l => region highWord l ∨ W l) := by
  shapes σ <;>
  · have hc := Save.code_eq σ base w key draw work k heap headLane
    refine (Cutoff.Call.run (R := externalByte) (M := M) (N := M)
      (lowerCall_listing σ base w) hc (by decide) (lowerInput hs)).resume ?_
    intro z out
    obtain ⟨b,q,hb⟩ := Arrays.highReturn (region_free highWord) out
      (hs.2.2 8 (u highAddr) rfl) (Arrays.holds _ _ M)
      (width := w) (key := key) (draw := draw) (work := work) (k := k) (heap := heap) (M := M)
    have regs : Abs s (σ.pc 2597) ((σ.reg 846,0)::addresses σ v) :=
      hs.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    have hz := returnRegs (n := σ.reg 2294) (c := σ.reg 57) regs hb.safe hb.line rfl
      (Arrays.highKept out hb)
    exact Single.seq (Block.Spec.inputs q stable_ext) (rest b hz)
      (fun l _ e => (Arrays.outside _ _ _ l e).symm) keep

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
