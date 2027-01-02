import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Candidate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite
import SigabaNeoStd.GPU.PTX.Block.Complete

/-! # Extracting both proposal formats from the compiled code -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Double Double.PTX

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s h c w e : ℕ}

def whiteStart (s w e : ℕ) :=
  point 77 [(77,w),(79,e),(60,s),(61,s/2),(62,cvt 64 s),(63,mask (s/2))]

def whiteReady (s : ℕ) (o : Offer) :=
  point 102 [(87,o.value),(86,o.b),(88,o.top.val),(85,0),(62,cvt 64 s)]

theorem white (u : Screen.At .white P t) (hs : s < 2^64) (hw : w < 2^64) :
    Preserves P t 80 blank blank M N (whiteStart s w e) (whiteReady s (sample 0 (s/2) w e)) := by
  cases a : bucket (bitsOf w) with
  | none =>
    have jump : taken (far w) = true := by rw [far_none a]; rfl
    rw [sample,a]
    refine protectedPath (path:=.read (.block 9 []
        (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,9,congrArg some jump,rfl,rfl,kept% 5]
  | some b =>
    have jump : taken (far w) = false := by rw [far_some a]; rfl
    have hit := signed_eq (h:=s/2) (by omega) hw a e
    rw [← doubleFlag hs,sample,a] at hit
    rw [sample,a]
    refine protectedPath (path:=.read (.block 9 []
        (.branch false (.block 15 [] .stop))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,9,congrArg some jump,rfl,15,rfl,rfl,
      congrArg some hit,congrArg some (scan_some a),congrArg some (pre_eq hw),kept% 2]

def gadgetStart (c h w e : ℕ) :=
  point 602 [(501,w),(500,e),(349,c),(313,h),(461,flag h),(468,mask h)]

def gadgetReady (c : ℕ) (o : Offer) :=
  point 626 [(520,o.value),(519,o.b),(518,o.top.val),(349,c)]

theorem gadget (u : Screen.At .gadget P t) (hh : h < 2^64) (hw : w < 2^64) :
    Preserves P t 513 blank blank M N (gadgetStart c h w e) (gadgetReady c (sample c h w e)) := by
  cases a : bucket (bitsOf w) with
  | none =>
    have jump : taken (far w) = true := by rw [far_none a]; rfl
    rw [sample,a]
    refine protectedPath (path:=.read (.block 8 []
        (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,8,congrArg some jump,rfl,rfl,kept% 4]
  | some b =>
    have jump : taken (far w) = false := by rw [far_some a]; rfl
    have hit : (AluOp.add 64).apply [side w ((AluOp.add 64).apply [offset h w e (flag h),
        (AluOp.mulLo 64).apply [h,extend (scan w)]]),c] =
        (delta w (amount h b.val w e) + c) % 2^64 := by
      rw [amount_eq hh hw a,side_eq _ (show amount h b.val w e < 2^64 from Nat.mod_lt _ (by decide))]
      rfl
    rw [sample,a]
    refine protectedPath (path:=.read (.block 8 []
        (.branch false (.block 15 [] .stop))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,8,congrArg some jump,rfl,15,rfl,rfl,
      congrArg some hit,congrArg some (scan_some a),congrArg some (pre_eq hw),kept% 1]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate
