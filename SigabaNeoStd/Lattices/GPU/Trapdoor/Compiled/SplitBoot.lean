import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitInput

/-!
# Recovering both signed components from the interleaved residue pairs
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout
open NormV (Group reads args_read)
open Lift.Grid.Split (place)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}

def coords (w : ℕ) (t : NormV.Id w) : SymRegs :=
  [(1,u (t.1.val%(4*w))),(2,u t.2.val),(8,u t.2.val),(9,u (index t))]

def lowerRow (draw work : Buffer) (base w : ℕ) (t : NormV.Id w) (x : ℤ) : SymRegs :=
  (34,u (lo x))::(5,u draw.addr)::(12,u (Lift.Grid.Split.slot (index t) 0))::
  (15,u work.addr + u (4*(2*pitch base w)))::coords w t

def imageRow (draw : Buffer) (w : ℕ) (t : NormV.Id w) (x y : ℤ) : SymRegs :=
  (56,u (lo y))::(35,u (hi x))::(34,u (lo x))::(5,u draw.addr)::coords w t

theorem recovered (a : NormV.Data) (i : ℕ) :
    Digits.Advance.signed (Digits.Advance.combine (u (a.main i).val) (u (a.aux i).val)) =
      u (lo (a.image i)) :=
  Digits.Advance.signed_eq (ZMod.val_lt _) (ZMod.val_lt _)

theorem boot (h : Input base w draw work heap d) (t : NormV.Id w) (N : Mem) :
    let P := machine base w draw work heap
    ∃ z, Lane P t (reads base w draw work) P.init N (P.env t).start z blank ∧
      Abs z 32 (lowerRow draw work base w t (d.low.image (index t))) := by
  intro P
  let args := [draw.addr,work.addr]
  let i := index t
  have h₀ : Param (4*w) 1 (kernel base w) args heap t (reads base w draw work) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1" 1,array]) t
      (h.proposal.ptr h.admit (by unfold imageIndex; omega)) (fun _ _ => args_read base w _ _ _ trivial) rfl rfl
  have h₁ := (paramWork h t).transport (args_read base w draw work) (fun _ _ => rfl)
  have limit := index_limit h.width t
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := (kernel base w)) (args := args) (heap := heap) t (by have := h.width; omega) (by decide) rfl
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) (kernel base w) t
  have hm := mad t (by omega : index t < 2^32)
  have addr := place (by omega : index t < 2^31)
  have ew := congrArg (fun x => wide x 4) addr
  rw [← hm] at ew addr
  obtain ⟨a,first,ha⟩ := straight (P := P) (t := t) (R := reads base w draw work)
    (M := P.init) (N := N) hs hc hw 12 [u draw.addr,u work.addr]
    ((5,u draw.addr)::(12,u (Lift.Grid.Split.slot i 0))::(13,u work.addr)::(14,wide (u (Lift.Grid.Split.slot i 0)) 4)::coords w t)
    rfl ⟨h₀,h₁,rfl,congrArg some addr,rfl,congrArg some ew,rfl,rfl,rfl,congrArg some hm,trivial⟩
  obtain ⟨x,y⟩ := loads h t (by decide : 0 < 2)
  obtain ⟨z,last,hz⟩ := straight (P := P) (t := t) (R := reads base w draw work)
    (M := P.init) (N := N) ha hc hw 20 [u (d.low.main i).val,u (d.low.aux i).val]
    (lowerRow draw work base w t (d.low.image i)) rfl (by
      refine Immediate.add (k := 4*(2*pitch base w)) (x := u work.addr)
        (by have := pitch_le base h.width; omega) rfl ?_
      exact ⟨x,y,congrArg some (recovered d.low i),rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,first.before last,hz⟩

theorem recoverBoth (h : Input base w draw work heap d) (t : NormV.Id w) (N : Mem) :
    let P := machine base w draw work heap
    ∃ z, Lane P t (reads base w draw work) P.init N (P.env t).start z blank ∧
      Abs z 54 (imageRow draw w t (d.low.image (index t)) (d.high.image (index t))) := by
  intro P
  let i := index t
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) t
  obtain ⟨s,first,hs⟩ := boot h t N
  obtain ⟨a,r,ha⟩ := sign (P := P) (t := t) (R := reads base w draw work) (M := P.init) (N := N)
    (src := 34) (dst := 35) hs hc rfl rfl (bound d.low i)
  have limit := index_limit h.width t
  have up := Lift.Grid.Split.upper (by omega : index t < 2^31)
  have ready := loads h t (by decide : 1 < 2)
  rw [← up] at ready
  obtain ⟨x,y⟩ := ready
  obtain ⟨z,last,hz⟩ := straight (P := P) (t := t) (R := reads base w draw work)
    (M := P.init) (N := N) ha hc hw 21 [u (d.high.main i).val,u (d.high.aux i).val]
    (imageRow draw w t (d.low.image i) (d.high.image i)) rfl
    ⟨x,y,congrArg some (recovered d.high i),rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨z,first.before (r.before last),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
