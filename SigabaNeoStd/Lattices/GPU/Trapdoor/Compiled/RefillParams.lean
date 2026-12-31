import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionArgs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel

/-!
# The refill launch reads its coin from the saved workspace
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp
open WorkLayout

abbrev Id := Threads 1 1
abbrev Group := Fin (1*1*1)
abbrev zero : Group := ⟨0,by decide⟩
abbrev headLane : Id := (zero,⟨0,by decide⟩)

def coins (base w : ℕ) (work : Buffer) : Buffer :=
  ⟨work.slot,work.offset+8*coinIndex base w,work.addr+8*coinIndex base w⟩

def args (base w : ℕ) (key draw work : Buffer) (k : ℕ) :=
  [key.addr,draw.addr,work.addr,(coins base w work).addr,k]

def launch (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :=
  grid 1 1 (args base w key draw work k) heap

/-- The launch of one shape. Every lane lemma is proved for both shapes. -/
abbrev Shape.machine (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) :=
  (launch base w key draw work k heap).prog (σ.kernel base w)

abbrev machine (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :=
  (shapeOf base).machine base w key draw work k heap

/-- The largest workspace offset of a supported profile fits a register. -/
theorem sum_le (base : ℕ) {w : ℕ} (hw : w ≤ 60) : sumIndex base w ≤ 2713926 := by
  have := pitch_le base hw
  unfold sumIndex coinIndex
  omega

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

theorem Shape.layout (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) :
    Device (n := 1*1*1) (σ.machine base w key draw work k heap) (σ.kernel base w).body := by
  cases σ <;> exact device (args := args base w key draw work k) (heap := heap) (x := 1) (y := 1)
    (d := Shape.kernel _ base w) rfl

theorem coinFits (h : work.Fits heap (4*(sumIndex base w+19)+4)) :
    (coins base w work).Fits heap 24 := by
  obtain ⟨al,m,hm,start,bound⟩ := h
  refine ⟨?_,m,hm,?_,?_⟩ <;> unfold coins <;> simp only <;> unfold sumIndex at bound <;> omega

theorem Shape.readArg (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) (t : Id) {i : ℕ}
    (hi : i < 4) (hd : (bufferAt key draw work (coins base w work) i).addr < 2^64) :
    Param 1 1 (σ.kernel base w) (args base w key draw work k) heap t
      argsOnly (262144*(i+1)) (bufferAt key draw work (coins base w work) i).addr := by
  cases σ <;>
  · refine decisionPointer (first := false) t hi hd rfl ?_
    interval_cases i <;> rfl

theorem Shape.readRound (σ : Shape) (base w : ℕ) (key draw work : Buffer) (heap : List Alloc)
    (t : Id) (hk : k ≤ 224) :
    let P := σ.machine base w key draw work k heap
    Load (P.env t) argsOnly P.init (.sp .param) 4 1310720 (u k).toNat := by
  intro P
  have vars : ((σ.kernel base w).vars 0).vars.filter (·.space == .param) =
      decisionVars false := by cases σ <;> rfl
  let name := decisionArg false 4
  have loc (i al : ℕ) (hi : i < 4) (h : 4 % al = 0) (hl : i % al = 0) :
      (P.env t).locate (.sp .param) al (1310720+i) = some (.byte name none i) := by
    change ((σ.kernel base w).vars 0).locate _ _ _ _ _ = _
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
  change (launch base w key draw work k heap).init (σ.kernel base w) (.byte name none i) = _
  cases σ
  · have he : ((decision_refill_kernel.params.zip (args base w key draw work k)).find?
        (·.1.name == name)) = some ((decision_refill_kernel.params[4]'(by decide +kernel)),k) := rfl
    change (launch base w key draw work k heap).init decision_refill_kernel _ = _
    simp only [launch,grid,shape,KLaunch.init,Loc.init,he]
  · have he : ((decision_refill_pos_kernel.params.zip (args base w key draw work k)).find?
        (·.1.name == name)) = some ((decision_refill_pos_kernel.params[4]'(by decide +kernel)),k) :=
            rfl
    change (launch base w key draw work k heap).init decision_refill_pos_kernel _ = _
    simp only [launch,grid,shape,KLaunch.init,Loc.init,he]

theorem Shape.initialRegs (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) (t : Id) :
    Abs (((σ.machine base w key draw work k heap).env t).start) 0 [(0,u t.2.val)] := by
  have hl : t.2.val < 256 := t.2.isLt
  cases σ <;>
  · refine ⟨rfl,rfl,?_⟩
    intro r v h
    match r with
    | 0 =>
      have he : u t.2.val = v := Option.some.inj h
      rw [← he,toNat_ofNat_lt (by omega)]
      conv_rhs => rw [← Nat.mod_eq_of_lt hl]
      rfl
    | _+1 => cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
