import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionArgs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-!
# The refill launch reads its coin from the saved workspace
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp


abbrev Id := Threads 1 1
abbrev Group := Fin (1*1*1)
abbrev zero : Group := ⟨0,by decide⟩
abbrev headLane : Id := (zero,⟨0,by decide⟩)

def coins (work : Buffer) : Buffer :=
  ⟨work.slot,work.offset+5608768,work.addr+5608768⟩

def args (key draw work : Buffer) (k : ℕ) :=
  [key.addr,draw.addr,work.addr,(coins work).addr,k]

def launch (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :=
  grid 1 1 (args key draw work k) heap

abbrev machine (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :=
  (launch key draw work k heap).prog decision_refill_kernel

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

theorem layout (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :
    Device (n := 1*1*1) (machine key draw work k heap) decision_refill_kernel.body :=
  device (args := args key draw work k) (heap := heap) (x := 1) (y := 1)
    (d := decision_refill_kernel) rfl

theorem coinFits (h : work.Fits heap 5608872) : (coins work).Fits heap 24 := by
  obtain ⟨al,m,hm,base,bound⟩ := h
  refine ⟨?_,m,hm,?_,?_⟩ <;> unfold coins <;> simp only <;> omega

theorem readArg (key draw work : Buffer) (k : ℕ) (heap : List Alloc) (t : Id) {i : ℕ}
    (hi : i < 4) (hd : (bufferAt key draw work (coins work) i).addr < 2^64) :
    Param 1 1 decision_refill_kernel (args key draw work k) heap t
      argsOnly (262144*(i+1)) (bufferAt key draw work (coins work) i).addr := by
  refine decisionPointer (first := false) t hi hd rfl ?_
  interval_cases i <;> rfl

theorem readRound (key draw work : Buffer) (heap : List Alloc) (t : Id) (hk : k ≤ 224) :
    let P := machine key draw work k heap
    Load (P.env t) argsOnly P.init (.sp .param) 4 1310720 (u k).toNat := by
  intro P
  have vars : (decision_refill_kernel.vars 0).vars.filter (·.space == .param) =
      decisionVars false := rfl
  let name := decisionArg false 4
  have loc (i al : ℕ) (hi : i < 4) (h : 4 % al = 0) (hl : i % al = 0) :
      (P.env t).locate (.sp .param) al (1310720+i) = some (.byte name none i) := by
    change (decision_refill_kernel.vars 0).locate _ _ _ _ _ = _
    unfold Vars.locate
    rw [vars]
    simp [name,decisionVars,param,List.findSome?_cons,h,hl]
    split_ifs <;> first | rfl | omega
  rw [toNat_ofNat_lt (by omega)]
  refine Load.of_map (f := fun i => .byte name none i)
    (elems (loc 0 4 (by decide) (by decide) (by decide))
      (fun i hi => loc i 1 hi (by decide) (Nat.mod_one i)))
    (fun _ _ => trivial) (by omega) ?_
  intro i _
  have he : ((decision_refill_kernel.params.zip (args key draw work k)).find?
      (·.1.name == name)) = some ((decision_refill_kernel.params[4]'(by decide +kernel)),k) := rfl
  change (launch key draw work k heap).init decision_refill_kernel (.byte name none i) = _
  simp only [launch,grid,shape,KLaunch.init,Loc.init,he]

theorem initialRegs (key draw work : Buffer) (k : ℕ) (heap : List Alloc) (t : Id) :
    Abs (((machine key draw work k heap).env t).start) 0 [(0,u t.2.val)] := by
  have hl : t.2.val < 256 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | _+1 => cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
