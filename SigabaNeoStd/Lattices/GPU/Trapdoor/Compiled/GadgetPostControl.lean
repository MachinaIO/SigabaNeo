import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLayout

/-!
# Control of the output loop of the binary gadget sampler

The output loop of `gadget_kernel` handles four rows per pass.

* Instructions 5111 to 5114 close a pass that continues: the row counter in
  register 4529 grows by four and the three row pointers move four rows on.
* Instructions 5172 to 5174 test the counter after the first three rows of a
  group. At 28 the lane leaves for the exit at instruction 5175. Otherwise
  it returns to instruction 5092 for the fourth row.

Neither segment reads or writes memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine)

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {b : ℕ}

private theorem count (hb : b < 28) : low32 (u b + u 4) = u (b+4) := by
  have e : u b + u 4 = u (b+4) := (UInt64.ofNat_add ..).symm
  rw [e]
  exact low32_ofNat (by omega)

private theorem move {a x k : ℕ} : addPtr a x + u k = addPtr a (x+k) := by
  have e : u (x+k) = u x + u k := UInt64.ofNat_add ..
  unfold addPtr
  rw [e,UInt64.add_assoc]

/-- Instructions 5111 to 5114: the row counter and the three row pointers
advance by four rows. -/
theorem advance (hb : b < 28) (hs : Abs s 5111 (pointers t b)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5115 (pointers t (b+4)) := by
  obtain ⟨a,p1,ha⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 5111) (ρ := pointers t b)
    (xs := [u b,u 4]) (w := u (b+4)) rfl rfl (congrArg some (count hb)) hs
  obtain ⟨c,p2,hc⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 5112)
    (xs := [addPtr p.draw.addr (8*Row.word t (b+3)),u 32768])
    (w := addPtr p.draw.addr (8*Row.word t (b+4+3))) rfl rfl
    (congrArg some (move.trans (congrArg (addPtr _) (by unfold Row.word; omega)))) ha
  obtain ⟨d,p3,hd⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 5113)
    (xs := [addPtr p.work.addr (4*residue t (b+3)),u 16384])
    (w := addPtr p.work.addr (4*residue t (b+4+3))) rfl rfl
    (congrArg some (move.trans (congrArg (addPtr _) (by unfold residue; omega)))) hc
  obtain ⟨z,p4,hz⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 5114)
    (xs := [addPtr p.out.addr (8*Row.word t (b+3)),u 32768])
    (w := addPtr p.out.addr (8*Row.word t (b+4+3))) rfl rfl
    (congrArg some (move.trans (congrArg (addPtr _) (by unfold Row.word; omega)))) hd
  refine ⟨z,p1.before (p2.before (p3.before p4)),hz.sub (Live.sub ?_)⟩
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

private theorem compare (hb : b ≤ 28) :
    (if (u b).toNat % 2^32 = (u 28).toNat % 2^32 then (1 : UInt64) else 0) =
      if b = 28 then 1 else 0 := by
  have e : (u b).toNat = b := toNat_ofNat_lt (by omega)
  have f : (u 28).toNat = 28 := rfl
  rw [e,f]
  have g : b % 2^32 = 28 % 2^32 ↔ b = 28 := by omega
  simp only [g]

/-- Instructions 5172 to 5174: at row counter 28 the lane leaves for the exit
at instruction 5175, otherwise it returns to instruction 5092. -/
theorem test (hb : b ≤ 28) (hs : Abs s 5172 (pointers t b)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (if b = 28 then 5175 else 5092) (pointers t b) := by
  obtain ⟨a,p1,ha⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 5172) (ρ := pointers t b)
    (xs := [u b,u 28]) (w := if b = 28 then 1 else 0) rfl rfl
    (congrArg some (compare hb)) hs
  by_cases h : b = 28
  · rw [ite_eq_left h] at ha ⊢
    obtain ⟨z,p2,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := M) (N := N) (v := 1)
      ha (Entry.code t) (dest := 5175) (p := 4598) rfl rfl (by decide)
    exact ⟨z,p1.before p2,hz.tail rfl⟩
  · rw [ite_eq_right h] at ha ⊢
    obtain ⟨c,p2,hc⟩ := fall (P := machine p) (t := t) (R := R) (M := M) (N := N)
      ha (Entry.code t) (dest := 5175) (p := 4598) rfl rfl
    obtain ⟨z,p3,hz⟩ := branch (P := machine p) (t := t) (R := R) (M := M) (N := N)
      hc (Entry.code t) (dest := 5092) (g := none) rfl rfl
    exact ⟨z,p1.before (p2.before p3),hz.tail rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
