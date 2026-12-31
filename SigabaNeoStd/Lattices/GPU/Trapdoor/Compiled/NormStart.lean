import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormInput

/-!
# Initialization and grid-stride addressing for one Gram row
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

variable {key : Buffer} {heap : List Alloc} {f : Data} {j : ℕ}

def atLoop (key : Buffer) (f : Data) (t : Id) (j : ℕ) : SymRegs :=
  [(12,u (j*256+t.2.val)),(8,u (accum f t.1.val t.2.val j)),
   (11,256),(10,u (t.1.val*31744)),(7,0),(5,u t.2.val),(4,u key.addr)]

def counter (k : ℕ) : UInt64 := if k < 124 then 1 else 0

def pointer (key : Buffer) (t : Id) (j : ℕ) :=
  u key.addr + wide (low32 (u (j*256+t.2.val) + u (t.1.val*31744))) 4

theorem address (key : Buffer) (t : Id) (hj : j < 124) :
    pointer key t j + 39223360 = addPtr key.addr (4*(9805840+pos t.1.val t.2.val j)) := by
  have hb := pos_lt t hj
  unfold pointer
  rw [← UInt64.ofNat_add,Nat.add_comm,show t.1.val*31744+(j*256+t.2.val) =
    pos t.1.val t.2.val j from rfl,low32_ofNat (by omega)]
  have he := stride (by omega : pos t.1.val t.2.val j < 2^32) (by decide : 4 < 2^32)
  rw [show (4:UInt64) = u 4 by rfl,he,show (39223360:UInt64) = u 39223360 by rfl,
    UInt64.add_assoc,← UInt64.ofNat_add,Nat.mul_add,Nat.add_comm (4*9805840)]
  rfl

theorem bump (t : Id) (hj : j < 124) :
    low32 (u (j*256+t.2.val) + 256) = u ((j+1)*256+t.2.val) := by
  have hl : t.2.val < 256 := t.2.isLt
  rw [show (256:UInt64) = u 256 by rfl,← UInt64.ofNat_add,low32_ofNat (by omega)]
  congr 1
  omega

theorem again (t : Id) (hj : j < 124) :
    (if (low32 (u (j*256+t.2.val)+256)).toNat%2^32 < 31744 then (1:UInt64) else 0) =
      counter (j+1) := by
  have hl : t.2.val < 256 := t.2.isLt
  rw [bump t hj,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold counter
  split_ifs <;> first | rfl | omega

theorem initialRegs (key : Buffer) (heap : List Alloc) (t : Id) :
    Abs (((machine key heap).env t).start) 0 [(0,u t.2.val),(1,u t.1.val),(2,256)] := by
  have hb : t.1.val < 31 := t.1.isLt
  have hl : t.2.val < 256 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | 1 =>
    have he : u t.1.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hb]
    rfl
  | 2 =>
    have he : (256:UInt64) = v := Option.some.inj h
    rw [← he]
    rfl
  | _+3 => cases h

theorem boot (h : Input key heap f) (t : Id) :
    let P := machine key heap
    ∃ s, Lane P t argsOnly P.init (memory key f) (P.env t).start s blank ∧
      Abs s 12 (atLoop key f t 0) := by
  intro P
  have arg : Param 31 1 norm_kernel [key.addr] heap t argsOnly 262144 key.addr :=
    arg0 (a := key) (n₁ := "_ZN6sigaba4mp1211norm_kernelEPNS0_3KeyE_param_0") (rest := [array]) t
      (h.target.ptr h.admit (by decide)) (fun _ _ => trivial) rfl rfl
  have hb : t.1.val < 31 := t.1.isLt
  have hl : t.2.val < 256 := t.2.isLt
  have flag : (if 31743 < (u t.2.val).toNat%2^32 then (1:UInt64) else 0) = 0 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  have offs : low32 (u t.1.val * 31744) = u (t.1.val*31744) := by
    rw [show (31744:UInt64) = u 31744 from rfl,← UInt64.ofNat_mul,low32_ofNat (by omega)]
  have hc : (P.env t).code = norm_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) norm_kernel t
  have zero : accum f t.1.val t.2.val 0 = 0 := by simp [accum]
  have init : u t.2.val = u (0*256+t.2.val) := by simp
  exact straight (P := P) (t := t) (R := argsOnly) (M := P.init) (N := memory key f) (initialRegs key heap t)
    hc hw 12 [u key.addr] (atLoop key f t 0) rfl ⟨arg,congrArg some flag,congrArg some init,
      congrArg some (congrArg u zero.symm),rfl,congrArg some offs,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
