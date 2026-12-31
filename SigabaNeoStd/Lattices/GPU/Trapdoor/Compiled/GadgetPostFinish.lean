import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostSetup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetClear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatus
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound

/-!
# The two epilogues of a leader in `gadget_kernel`

A leader of a coefficient ends in one of two ways.

* With verdict zero it passes the status block from instruction 5019 to
  instruction 5069 without touching memory.
* With verdict one it arrives at instruction 5037 after the atomic status
  update and writes zero to its word of each of the 31 gadget rows.

Both continue at instruction 5069 with the special registers, reload the
pointers, run the output loop and exit at instruction 5175. The lane writes
the residues and the words of `out->x` of all 31 rows.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff Bounded machine)
variable {p : Params} {t : Id p} {R : WriteSet} {M N K : Mem} {s a : Thread} {ρ : SymRegs}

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

/-- Instructions 5069 to 5175: a lane that holds the special registers reloads
the pointers, serves all 31 rows and exits. -/
theorem tail (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (d : Data t M N) (ha : Abs a 5069 (Entry.initial t)) :
    ∃ z, Lane (machine p) t R M N a z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨b,first,hb⟩ := setup (R := globals) (N := N) h hw (fun n i => ⟨n,i,rfl⟩) d.act ha
  have first : Lane (machine p) t R M N a b blank :=
    Spec.inputs (S := R) (first.toSpec (x := ⟨fun _ => a,M⟩) (y := ⟨fun _ => b,N⟩) rfl rfl
      (fun l hl => by
        obtain ⟨n,i,rfl⟩ := hl
        exact init n i) (fun _ _ => rfl)) (fun l hl => by
        obtain ⟨n,i,rfl⟩ := hl
        exact ro n i)
  obtain ⟨c,run,hc⟩ := loop d hb
  have run : Lane (machine p) t R M N b c (both t) := Spec.inputs run rd
  have line : ((machine p).env t).code[c.pc]? = some (none,.exit) := by
    rw [Entry.code t,hc.2.1]
    exact Entry.exit_code
  have leave := Lane.exit (P := machine p) (t := t) (R := blank) (M := M) (N := N) hc.1 line
  have e : (fun l => both t l ∨ blank l) = both t := funext fun _ => propext (or_iff_left id)
  have all := (first.before run).follow leave (fun _ hl => hl.elim) (fun _ _ hl => hl)
  rw [e] at all
  exact ⟨_,all,rfl,hc.1⟩

/-- The epilogue of a leader with verdict zero: from instruction 5019 it
skips the status update, serves all 31 rows and exits. -/
theorem success (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (hs : Abs s 5019 (Context.complete t 0 0)) (lead : Entry.lane t = 0) (d : Data t M N) :
    ∃ z, Lane (machine p) t R M N s z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨a,σ,first,ha,keeps⟩ := Status.pass (R := blank) (N := N) hs rfl lead rfl
  have first : Lane (machine p) t R M N s a blank :=
    Spec.inputs (S := R) (first.toSpec (x := ⟨fun _ => s,M⟩) (y := ⟨fun _ => a,N⟩) rfl rfl
      (fun _ hl => hl.elim) (fun _ _ => rfl)) (fun _ hl => hl.elim)
  have live : Live σ (Entry.initial t) :=
    ⟨keeps.get (by decide) rfl,keeps.get (by decide) rfl,keeps.get (by decide) rfl,trivial⟩
  obtain ⟨z,rest,hz⟩ := tail h hw ro rd init d (ha.sub live.sub)
  exact ⟨z,first.before rest,hz⟩

/-- The epilogue of a leader with verdict one: from instruction 5037 it
clears its word of each gadget row, serves all 31 rows from the memory `K`
with the cleared words and exits. `K` is `M` outside the cleared words. -/
theorem failure (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, source t l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (hs : Abs s 5037 ρ) (live : Live ρ (Context.destination t)) (d : Data t K N)
    (zeros : ∀ i < Row.count, p.out.initialized K 8 (Row.word t i) 0)
    (keep : ∀ l, ¬Clear.cleared t l → K l = M l) :
    ∃ z, Lane (machine p) t R M N s z (both t) ∧ Maximum.halt (machine p) t z := by
  obtain ⟨a,first,ha⟩ := Clear.run (R := R) (M := M) d.out d.admit d.act (Nat.le_refl _)
    (live.sub 23 _ rfl) zeros hs
  have regs : Live (Clear.regs ρ) (Entry.initial t) :=
    ⟨(Clear.look_regs (by decide)).trans (live.sub 0 _ rfl),
      (Clear.look_regs (by decide)).trans (live.sub 1 _ rfl),
      (Clear.look_regs (by decide)).trans (live.sub 2 _ rfl),trivial⟩
  obtain ⟨z,rest,hz⟩ := tail (M := K) h hw ro rd
    (fun n i => (keep _ (cleared_heap n i)).trans (init n i)) d (ha.sub regs.sub)
  have e : (fun l => Clear.cleared t l ∨ both t l) = both t :=
    funext fun _ => propext (or_iff_right_of_imp cleared_both)
  have all := Quotient.Round.chain first rest (fun l _ hl => keep l hl)
    (fun _ hl hn => (hn (cleared_both hl)).elim)
  rw [e] at all
  exact ⟨z,all,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
