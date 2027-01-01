import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetClear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStart
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatusWord

/-!
# Status branch and preparation of the atomic maximum

The leader keeps the width and destination across the status update.
An invalid target takes priority even over failure of the proposal.
A valid target propagates a previous error, or reports exhaustion.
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

/-! ## The reported status -/

/-- The status that a failed leader reports: 2 for a target word out of range,
otherwise the status of the proposal, with 1 in place of zero. -/
def verdict (c : UInt64) (st : ℕ) : ℕ := if c = 0 then (if st = 0 then 1 else st) else 2

theorem verdict_lt (c : UInt64) (hst : st < 2^32) : verdict c st < 2^32 := by
  unfold verdict
  split_ifs <;> omega

theorem verdict_pos (c : UInt64) (st : ℕ) : 0 < verdict c st := by
  unfold verdict
  split_ifs <;> omega

theorem selectWord (hst : st < 2^32) :
    (if (if (u st).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then (1 : UInt64) else 0) = 0
      then u st else UInt64.ofNat 1) = u (if st = 0 then 1 else st) := by
  rw [toNat_ofNat_lt (show st < 2^64 by omega),Nat.mod_eq_of_lt hst]
  change (if (if st = 0 then (1 : UInt64) else 0) = 0 then u st else 1) = _
  by_cases h : st = 0
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (by decide)]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_left rfl]

private theorem tested (hs : Abs s 30 (Context.complete t c flag)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 33 ((31,if lane t = 0 then 0 else 1)::Context.complete t c flag) :=
  straight (R := R) (M := M) (N := N) hs (Entry.code t) (Entry.window t) 3 []
    ((31,if lane t = 0 then 0 else 1)::Context.complete t c flag) rfl
    ⟨congrArg some (by rw [Entry.leader]; exact DigitStore.leaderWord t),by live⟩

theorem retire (hs : Abs s 30 (Context.complete t c flag)) (ne : lane t ≠ 0) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Maximum.halt (machine p) t z := by
  obtain ⟨a,l,ha⟩ := tested (R := R) (M := M) (N := N) hs
  rw [ite_eq_right ne] at ha
  obtain ⟨b,m,hb⟩ := taken (R := R) (M := M) (N := N) ha (Entry.code t)
    (p := 31) (v := 1) (dest := 132) rfl rfl (by decide)
  have exit : ((machine p).env t).code[b.pc]? = some (none,.exit) := by
    rw [Entry.code t,hb.2.1]
    exact Entry.exit_code (p := p)
  exact ⟨_,l.before (m.before (Lane.exit hb.1 exit)),rfl,hb.1⟩

private theorem leader (h : Bounded p) (hs : Abs s 30 (Context.complete t c flag))
    (lead : lane t = 0) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 36 ((33,u (1-flag.toNat%2))::(24,c)::Clear.frame t) := by
  obtain ⟨a,l,ha⟩ := tested (R := R) (M := M) (N := N) hs
  rw [ite_eq_left lead] at ha
  obtain ⟨b,m,hb⟩ := fall (R := R) (M := M) (N := N) ha (Entry.code t)
    (p := 31) (dest := 132) rfl rfl
  obtain ⟨y,n,hy⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N)
    (o := .mov) (dst := 32) (as := [.imm p.width]) (w := u p.width) rfl
    (Immediate.imm (by have := h.width; omega)) rfl hb
  obtain ⟨z,q,hz⟩ := straight (R := R) (M := M) (N := N) hy (Entry.code t)
    (Entry.window t) 1 [] ((33,u (1-flag.toNat%2))::(24,c)::Clear.frame t) rfl (by live)
  exact ⟨z,l.before (m.before (n.before q)),hz⟩

theorem pass (h : Bounded p) (hs : Abs s 30 (Context.complete t 0 0)) (lead : lane t = 0) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 61 (Post.arguments t) := by
  obtain ⟨a,l,ha⟩ := leader (R := R) (M := M) (N := N) h hs lead
  obtain ⟨z,m,hz⟩ := taken (R := R) (M := M) (N := N) ha (Entry.code t)
    (p := 33) (v := 1) (dest := 61) rfl rfl (by decide)
  exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

private theorem select (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i))
    (hr : c = 0 → ∀ l, p.draw.field 4 (drawStatus p.width) l → R l)
    (hs : Abs s 38 ((34,2)::(24,c)::Clear.frame t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 45 ((34,u (verdict c st))::Clear.frame t) := by
  by_cases e : c = 0
  · subst e
    obtain ⟨a,l,ha⟩ := fall (R := R) (M := (machine p).init) (N := N)
      hs (Entry.code t) (p := 24) (dest := 45) rfl rfl
    have fit : 4*drawStatus p.width < 2^64 := by
      have := h.bounded.width.2
      unfold drawStatus WorkLayout.imageIndex
      omega
    have ld := Entry.readStatus h t (hr rfl)
    have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
        (addPtr p.draw.addr (4*drawStatus p.width)).toNat (u st).toNat := by
      rw [toNat_ofNat_lt ((Entry.status_lt h).trans (by decide))]
      exact ld
    obtain ⟨z,m,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) ha
      (Entry.code t) (Entry.window t) 6 [u p.draw.addr,u st]
      ((34,u (verdict 0 st))::Clear.frame t) rfl (by
        refine ⟨Entry.readDraw h.bounded ro t,?_⟩
        refine Immediate.alu (v := u p.draw.addr) rfl ?_
        refine Immediate.add (x := u p.draw.addr) fit rfl ?_
        exact ⟨ld',congrArg some (selectWord (Entry.status_lt h)),by live⟩)
    exact ⟨z,l.before m,hz⟩
  · obtain ⟨z,l,hz⟩ := taken (R := R) (M := (machine p).init) (N := N)
      hs (Entry.code t) (p := 24) (v := c) (dest := 45) rfl rfl e
    rw [verdict,ite_eq_right e]
    exact ⟨z,l,hz.sub (Live.sub (by live))⟩

def armed (t : Id p) (a : ℕ) : SymRegs :=
  (42,addPtr p.out.addr (4*WorkLayout.ap p.width))::(34,u a)::Clear.frame t

theorem arm (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i))
    (hs : Abs s 30 (Context.complete t c 1)) (lead : lane t = 0)
    (hr : c = 0 → ∀ l, p.draw.field 4 (drawStatus p.width) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 48 (armed t (verdict c st)) := by
  obtain ⟨a,l,ha⟩ := leader (R := R) (M := (machine p).init) (N := N) h.bounded hs lead
  obtain ⟨b,m,hb⟩ := fall (R := R) (M := (machine p).init) (N := N)
    ha (Entry.code t) (p := 33) (dest := 61) rfl rfl
  obtain ⟨y,n,hy⟩ := straight (R := R) (M := (machine p).init) (N := N) hb (Entry.code t)
    (Entry.window t) 1 [] ((34,2)::(24,c)::Clear.frame t) rfl (by live)
  obtain ⟨u₁,q,hu⟩ := select (N := N) h ro hr hy
  have fit : 4*WorkLayout.ap p.width < 2^64 := by
    have := h.bounded.width.2
    unfold WorkLayout.ap
    omega
  obtain ⟨z,r,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hu
    (Entry.code t) (Entry.window t) 3 [u p.out.addr] (armed t (verdict c st)) rfl (by
      refine ⟨Entry.readOut h.bounded ro t,?_⟩
      refine Immediate.alu (v := u p.out.addr) rfl ?_
      refine Immediate.add (x := u p.out.addr) fit rfl ?_
      live)
  exact ⟨z,l.before (m.before (n.before (q.before r))),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
