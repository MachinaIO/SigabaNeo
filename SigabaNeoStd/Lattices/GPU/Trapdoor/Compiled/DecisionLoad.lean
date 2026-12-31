import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInput

/-!
# Loading one block sum per tile on a valid key

A zero key status takes the branch at instruction 14. Instructions 19 to 26
load the 128-bit partial sum of the thread's tile, or leave zero beyond the
124 tiles, and reach the first warp tree at instruction 27.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

/-- The two words of tile `i` in `Work::partial[0]`, high word first as loaded. -/
theorem words (h : Input key draw work coins heap f) (t : Id) {i : ℕ} (hi : i < 124) :
    let P := machine key draw work coins heap
    Load (P.env t) (reads key work) P.init (.sp .global) 8
      (u work.addr + wide (u i) 16 + 5586952).toNat (u (Sum.hi (f.partials i))).toNat ∧
    Load (P.env t) (reads key work) P.init (.sp .global) 8
      (u work.addr + wide (u i) 16 + 5586944).toNat (u (Sum.lo (f.partials i))).toNat := by
  intro P
  obtain ⟨a,b⟩ := h.partials i hi
  have low := Buffer.load (R := reads key work) h.target h.admit rfl (.inr rfl)
    (by omega) t (fun _ e => .inr ⟨2*i,by omega,by
      rw [show 698368+2*i = 2*(349184+i) by omega];exact e⟩) a
  have high := Buffer.load (R := reads key work) h.target h.admit rfl (.inr rfl)
    (by omega) t (fun _ e => .inr ⟨2*i+1,by omega,by
      rw [show 698368+(2*i+1) = 2*(349184+i)+1 by omega];exact e⟩) b
  have wd := stride (by omega : i < 2^32) (by decide : 16 < 2^32)
  rw [addPtr,show 8*(2*(349184+i)) = 16*i+5586944 by omega,
    show u (16*i+5586944) = u (16*i) + u 5586944 from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← wd,← word_lo] at low
  rw [addPtr,show 8*(2*(349184+i)+1) = 16*i+5586952 by omega,
    show u (16*i+5586952) = u (16*i) + u 5586952 from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← wd,← word_hi] at high
  exact ⟨high,low⟩

theorem beginBlock (h : Input key draw work coins heap f) (ok : f.status = 0)
    (c : Group) (N : Mem) :
    Begin (n := 1*1*1) (machine key draw work coins heap) ports c (pointers key draw) (f.terms c)
      (reads key work) (fun _ => blank) N := by
  intro t ht
  change Id at t
  let P := machine key draw work coins heap
  have hc : (P.env t).code = decision_first_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      decision_first_kernel t
  have hl : t.2.val < 256 := t.2.isLt
  obtain ⟨s,pre,hs⟩ := boot h t N
  have r : Lane P t (reads key work) P.init N (P.env t).start s blank :=
    Block.Spec.inputs pre (fun _ e => .inl e)
  rw [checked,ok] at hs
  obtain ⟨a,go,ha⟩ := taken (P := P) (t := t) (M := P.init) (N := N) (R := reads key work)
    (v := 1) hs hc (dest := 19) rfl rfl (by decide)
  suffices run : ∃ z, Lane P t (reads key work) P.init N a z blank ∧
      Abs z 27 (regs ports ports.input t.2.val (f.terms c t.2.val) (pointers key draw)) by
    obtain ⟨z,b,hz⟩ := run
    exact ⟨z,Block.Spec.inputs (r.before (go.before b)) (fun _ e => .inl e),hz⟩
  by_cases hi : t.2.val < 124
  · have flag : (if 123 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
    have val : f.terms c t.2.val = f.partials t.2.val := ite_eq_left hi
    obtain ⟨high,low⟩ := words h t hi
    rw [val]
    exact straight (P := P) (t := t) (R := reads key work) (M := P.init) (N := N) ha hc hw 8
      [u (Sum.hi (f.partials t.2.val)),u (Sum.lo (f.partials t.2.val))] _ rfl
      ⟨congrArg some flag,high,low,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have flag : (if 123 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0) = 1 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
    have val : f.terms c t.2.val = 0 := ite_eq_right hi
    rw [val]
    obtain ⟨b,test,hb⟩ := straight (P := P) (t := t) (R := reads key work) (M := P.init) (N := N)
      ha hc hw 3 [] ((16,1)::regs ports ports.input t.2.val 0 (pointers key draw)) rfl
      ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := t) (M := P.init) (N := N) (R := reads key work)
      (v := 1) hb hc (dest := 27) rfl rfl (by decide)
    exact ⟨z,test.before jump,hz.sub (Live.sub
      (ρ := (16,1)::regs ports ports.input t.2.val 0 (pointers key draw))
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
