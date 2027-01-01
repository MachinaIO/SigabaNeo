import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatusSteps

/-!
# The atomic maximum on the output status

All contributions use the same aligned word. The path after the atomic
operation is independent of the old status, for every interleaving.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine launch lane Bounded Input)
open WorkLayout (drawStatus)
open Maximum (Word Path)

variable {p : Params} {t : Id p} {s : Thread} {R W : WriteSet} {M N : Mem}
    {tgt ap : ℕ → ℕ} {st n a : ℕ} {c flag : UInt64}

theorem word (fit : p.out.Fits p.heap n) (admit : (launch p).Admits (kernel p.base p.width))
    (hn : outBytes p.width ≤ n) (t : Id p) :
    ((machine p).env t).bytes (.sp .global) (status p).n (status p).n
      (addPtr p.out.addr (4*WorkLayout.ap p.width)).toNat = some (status p).locs :=
  Buffer.atomicAddress (Buffer.address (i := WorkLayout.ap p.width) (w := 4) fit admit
    (Entry.globals (p := p)) (.inl rfl) hn t)

theorem atomLine (hs : Abs s 48 (armed t a)) :
    ((machine p).env t).code[s.pc]? =
      some (none,(status p).instr 43 (.disp 42 64 0) (.reg 34)) := by
  rw [Entry.code t,hs.2.1]
  rfl

theorem atomPointer (hs : Abs s 48 (armed t a)) :
    s.val ((machine p).env t) (.disp 42 64 0) =
      some (addPtr p.out.addr (4*WorkLayout.ap p.width)).toNat :=
  src_ok hs (Entry.window t) rfl

theorem atomValue (hs : Abs s 48 (armed t a)) (ha : a < 2^32) :
    s.val ((machine p).env t) (.reg 34) = some a := by
  have e := src_ok (P := machine p) (t := t) hs (Entry.window t) (a := .reg 34)
    (x := u a) rfl
  rwa [toNat_ofNat_lt (by omega)] at e

theorem returned (hs : Abs s 48 (armed t a)) {old : ℕ} (ho : old < 2^32) :
    Abs (s.set 43 old).adv 49 (Clear.frame t) := by
  have set := hs.set 43 (u old)
  rw [toNat_ofNat_lt (by omega)] at set
  exact set.sub (Live.sub (by live))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
