import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormInput

/-!
# Initialization and grid-stride addressing for one Gram row
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

variable {key : Buffer} {heap : List Alloc} {f : Data} {j : ℕ}

def atLoop (key : Buffer) (f : Data) (t : Id w) (j : ℕ) : SymRegs :=
  [(12,u (j*256+t.2.val)),(8,u (accum w f t.1.val t.2.val j)),
   (11,256),(10,u (t.1.val*(w*1024))),(7,0),(5,u t.2.val),(4,u key.addr)]

def counter (w : ℕ) (k : ℕ) : UInt64 := if k < (4*w) then 1 else 0

def pointer (key : Buffer) (t : Id w) (j : ℕ) :=
  u key.addr + wide (low32 (u (j*256+t.2.val) + u (t.1.val*(w*1024)))) 4

theorem address (small : w ≤ 60) (key : Buffer) (t : Id w) (hj : j < (4*w)) :
    off (pointer key t j) (4*gramHi w) = addPtr key.addr (4*(gramHi w+pos w t.1.val t.2.val j)) := by
  have hb := pos_lt t hj
  have := Nat.mul_le_mul small small
  rw [off_eq]
  unfold pointer
  rw [← UInt64.ofNat_add,Nat.add_comm,show t.1.val*(w*1024)+(j*256+t.2.val) =
    pos w t.1.val t.2.val j from rfl,low32_ofNat (by omega)]
  have he := stride (by omega : pos w t.1.val t.2.val j < 2^32) (by decide : 4 < 2^32)
  rw [show (4:UInt64) = u 4 by rfl,he,
    UInt64.add_assoc,← UInt64.ofNat_add,Nat.mul_add 4 (gramHi w) (pos w t.1.val t.2.val j),Nat.add_comm (4*gramHi w)]
  rfl

theorem bump (small : w ≤ 60) (t : Id w) (hj : j < (4*w)) :
    low32 (u (j*256+t.2.val) + 256) = u ((j+1)*256+t.2.val) := by
  have hl : t.2.val < 256 := t.2.isLt
  rw [show (256:UInt64) = u 256 by rfl,← UInt64.ofNat_add,low32_ofNat (by omega)]
  congr 1
  omega

theorem again (small : w ≤ 60) (t : Id w) (hj : j < (4*w)) :
    (if (low32 (u (j*256+t.2.val)+256)).toNat%2^32 < (w*1024) then (1:UInt64) else 0) =
      counter w (j+1) := by
  have hl : t.2.val < 256 := t.2.isLt
  rw [bump small t hj,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold counter
  split_ifs <;> first | rfl | omega

theorem initialRegs (small : w ≤ 60) (key : Buffer) (heap : List Alloc) (t : Id w) :
    Abs (((machine w key heap).env t).start) 0 [(0,u t.2.val),(1,u t.1.val),(2,256)] := by
  have hb : t.1.val < w := by simpa using t.1.isLt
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

/-- Register 10 holds the same row offset in the shifted and multiplied forms. -/
private theorem setRow {e : Env Reg Loc} {R : WriteSet} {M N : Mem} {ρ : SymRegs}
    {xs : List PInstr} {Q : SymRegs → Prop} {c : ℕ}
    (small : w ≤ 60) (hc : c < w) (h : look ρ 9 = some (u c))
    (next : check e R M N xs ((10,u (c*(w*1024)))::ρ) [] [] Q) :
    check e R M N (scale w :: xs) ρ [] [] Q := by
  have bound : c*(w*1024) < 2^32 :=
    (Nat.mul_le_mul (hc.le.trans small) (by omega : w*1024 ≤ 61440)).trans_lt (by decide)
  unfold scale
  split
  · rename_i eq
    have hk : (w*1024).log2 < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
    apply Immediate.alu _ next
    rw [Immediate.regImm h (by omega : (w*1024).log2 < 2^64)]
    change some (shl32 (u c) (u (w*1024).log2)) = _
    rw [shl32,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega : (w*1024).log2 < 2^32),
      show (w*1024).log2.min 32 = _ from Nat.min_eq_left hk.le,Nat.shiftLeft_eq,eq,
      Nat.mod_eq_of_lt bound]
  · apply Immediate.alu _ next
    rw [Immediate.regImm h (by omega : w*1024 < 2^64)]
    change some (low32 (u c*u (w*1024))) = _
    rw [← UInt64.ofNat_mul,low32_ofNat bound]

theorem boot (h : Input w key heap f) (t : Id w) :
    let P := machine w key heap
    ∃ s, Lane P t argsOnly P.init (memory w key f) (P.env t).start s blank ∧
      Abs s 12 (atLoop key f t 0) := by
  intro P
  have small := h.width
  have arg : Param w 1 (kernel w) [key.addr] heap t argsOnly 262144 key.addr :=
    arg0 (a := key) (n₁ := "_ZN6sigaba4mp1211norm_kernelEPNS0_3KeyE_param_0") (rest := [array]) t
      (h.target.ptr h.admit (by omega)) (fun _ _ => trivial) rfl rfl
  have hb : t.1.val < w := by simpa using t.1.isLt
  have hl : t.2.val < 256 := t.2.isLt
  have flag : (if (w*1024-1) < (u t.2.val).toNat%2^32 then (1:UInt64) else 0) = 0 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  have hc : (P.env t).code = (kernel w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) (kernel w) t
  have zero : accum w f t.1.val t.2.val 0 = 0 := by simp [accum]
  have init : u t.2.val = u (0*256+t.2.val) := by simp
  refine straight (P := P) (t := t) (R := argsOnly) (M := P.init) (N := memory w key f)
    (initialRegs small key heap t) hc hw 12 [u key.addr] (atLoop key f t 0) rfl ⟨arg,?_⟩
  iterate 2 refine Immediate.alu rfl ?_
  refine Immediate.step (k := w*1024-1) (x := u t.2.val) (v := 0) (by omega) rfl ?_ ?_
  · change some (if (u (w*1024-1)).toNat%2^32 < (u t.2.val).toNat%2^32
      then (1:UInt64) else 0) = _
    rw [toNat_ofNat_lt (by omega : w*1024-1 < 2^64),
      Nat.mod_eq_of_lt (by omega : w*1024-1 < 2^32),flag]
  iterate 2 refine Immediate.alu rfl ?_
  refine ⟨rfl,?_⟩
  refine Immediate.alu rfl ?_
  refine setRow small hb rfl ?_
  exact ⟨congrArg some init,congrArg some (congrArg u zero.symm),rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
