import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# Two-word writes of signed 128-bit coefficients
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 265000

theorem backed.writePair {p : Buffer} {N : Mem} {f : ℕ → ℤ} {start : ℕ}
    {w x y z n i : ℕ} {args : List ℕ} {heap : List Alloc} {d : KDecoded}
    (h : backed p N (halves start f))
    (hp : p.Fits heap n) (ha : (shape w x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (al : p.addr%16 = 0) (hlt : 16*(start+i)+16 ≤ n) (t : Lanes w x y z) :
    WriteVector (((shape w x y z args heap).prog d).env t) N (.sp .global)
      8 (addPtr p.addr (16*(start+i))).toNat [u (lo (f i)),u (hi (f i))] (duo p (start+i)) := by
  have low := h.store (i := 2*(start+i)) hp ha hd (by omega) t
  have high := h.store (i := 2*(start+i)+1) hp ha hd (by omega) t
  obtain ⟨_,alloc,found,eq,sz⟩ := hp
  have hmax := ha.2.2.2.2.1 alloc (List.mem_of_getElem? found)
  rw [Native.add_val (by omega)] at low high ⊢
  rw [halves_low,← word_lo,show 8*(2*(start+i)) = 16*(start+i) by omega] at low
  rw [halves_high,← word_hi,show p.addr+8*(2*(start+i)+1) = p.addr+16*(start+i)+8 by omega] at high
  refine Buffer.writePair (ls := [(List.range 16).map fun j =>
    .heap p.slot (p.offset+16*(start+i)+j)]) ?_ low high
  rw [← eq,Nat.add_assoc]
  exact globalOfNoGlobals hd ha _ _ found (by decide) (by omega) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
