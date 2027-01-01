import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatus
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound

/-!
# Completed and cleared columns use the same output loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Entry (Params Id machine launch coeff rows Active Bounded)
open WorkLayout (pitch)
open LiftFix (lo)

variable {p : Params} {t : Id p} {s z : Thread} {ρ : SymRegs} {R W : WriteSet}
    {M N : Mem} {i x : ℕ} {d : ℤ}

variable {K : Mem} {a : Thread}

/-- Variables without a place: the pointer arguments of the kernel. -/
def globals : WriteSet := fun l => ∃ n i, l = .byte n none i

/-- Every byte that the stores after the status update clear is written by the output loop. -/
theorem cleared_both {l : Loc} (h : Clear.cleared t l) : both t l := by
  obtain ⟨i,hi,hf⟩ := h
  exact ⟨i,hi,.inr hf⟩

/-- The stores after the status update clear no pointer argument. -/
theorem cleared_heap (n : String) (i : ℕ) : ¬Clear.cleared t (.byte n none i) := by
  rintro ⟨_,_,_,_,e⟩
  cases e

/-- Read the pointer arguments, serve all rows and exit. -/
theorem tail (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (d : Data t M N) (ha : Abs a 61 (arguments t)) :
    ∃ z, Lane (machine p) t R M N a z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨b,first,hb⟩ := setup (R := globals) (N := N) h hw (fun n i => ⟨n,i,rfl⟩) ha
  have first : Lane (machine p) t R M N a b blank :=
    Spec.inputs (S := R) (first.toSpec (x := ⟨fun _ => a,M⟩) (y := ⟨fun _ => b,N⟩) rfl rfl
      (fun l hl => by
        obtain ⟨n,i,rfl⟩ := hl
        exact init n i) (fun _ _ => rfl)) (fun l hl => by
        obtain ⟨n,i,rfl⟩ := hl
        exact ro n i)
  obtain ⟨c,run,hc⟩ := loop d h.width.1 hb
  have run : Lane (machine p) t R M N b c (both t) := Spec.inputs run rd
  have line : ((machine p).env t).code[c.pc]? = some (none,.exit) := by
    rw [Entry.code t,hc.2.1]
    exact Entry.exit_code (p := p)
  have leave := Lane.exit (P := machine p) (t := t) (R := blank) (M := M) (N := N) hc.1 line
  have e : (fun l => both t l ∨ blank l) = both t := funext fun _ => propext (or_iff_left id)
  have all := (first.before run).follow leave (fun _ hl => hl.elim) (fun _ _ hl => hl)
  rw [e] at all
  exact ⟨_,all,rfl,hc.1⟩

theorem success (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (hs : Abs s 30 (Context.complete t 0 0)) (lead : Entry.lane t = 0) (d : Data t M N) :
    ∃ z, Lane (machine p) t R M N s z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨a,first,ha⟩ := Status.pass (M := M) (N := N) (R := R) h hs lead
  obtain ⟨z,rest,hz⟩ := tail h hw ro rd init d ha
  exact ⟨z,first.before rest,hz⟩

/-- Clear all rows and start the output loop in the resulting memory. -/
theorem failure (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (hs : Abs s 49 (Clear.frame t)) (d : Data t K N)
    (zeros : ∀ i < p.width, p.out.initialized K 8 (Row.word t i) 0)
    (keep : ∀ l, ¬Clear.cleared t l → K l = M l) :
    ∃ z, Lane (machine p) t R M N s z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨a,first,ha⟩ := Clear.run (R := R) (M := M) h d.out d.admit d.act zeros hs
  obtain ⟨z,rest,hz⟩ := tail (M := K) h hw ro rd
    (fun n i => (keep _ (cleared_heap n i)).trans (init n i)) d ha
  have e : (fun l => Clear.cleared t l ∨ both t l) = both t :=
    funext fun _ => propext (or_iff_right_of_imp cleared_both)
  have all := Quotient.Round.chain first rest (fun l _ hl => keep l hl)
    (fun _ hl hn => (hn (cleared_both hl)).elim)
  rw [e] at all
  exact ⟨z,all,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
