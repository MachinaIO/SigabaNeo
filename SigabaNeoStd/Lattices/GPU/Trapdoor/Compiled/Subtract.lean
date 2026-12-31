import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ZeroPower
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Butterflies

/-!
# The final conditional subtraction in public-key generation
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

def delta (a b : UInt64) :=
  let g := low32 a
  let flag : UInt64 := if g.toNat % 2^32 < b.toNat % 2^32 then 1 else 0
  low32 ((if flag = 0 then g else low32 (g+2013265921)) - b)

theorem delta_eq {a : ℕ} (ha : a < 2013265921) (b : ZMod 2013265921) :
    (delta (u a) (u b.val)).toNat = (Table.sub (a : ZMod 2013265921) b).val := by
  have hb := b.val_lt
  rw [delta,low32_ofNat (by omega),toNat_ofNat_lt (by omega : a < 2^64),
    toNat_ofNat_lt (by omega : b.val < 2^64),Nat.mod_eq_of_lt (by omega : a < 2^32),
    Nat.mod_eq_of_lt (by omega : b.val < 2^32),Table.sub,ZMod.val_natCast_of_lt ha,
    ZMod.val_natCast,subWord]
  by_cases h : a < b.val
  · rw [ite_eq_left h,ite_eq_right (by decide : ¬(1 : UInt64) = 0),
      ite_eq_right (by omega : ¬b.val ≤ a), low32_toNat,UInt64.toNat_sub,low32_toNat,
      UInt64.toNat_add,toNat_ofNat_lt (by omega : a < 2^64),
      toNat_ofNat_lt (by omega : b.val < 2^64)]
    change (2^64 - b.val + (a+2013265921)%2^64%2^32)%2^64%2^32 = _
    omega
  · rw [ite_eq_right h,ite_eq_left rfl,ite_eq_left (by omega : b.val ≤ a),
      low32_toNat,UInt64.toNat_sub,toNat_ofNat_lt (by omega : a < 2^64),
      toNat_ofNat_lt (by omega : b.val < 2^64)]
    omega

variable {b w : ℕ}

abbrev Id (w : ℕ) := Threads (4*w) 1
abbrev Values := ℕ → ZMod 2013265921

def launch (w : ℕ) (dst : Buffer) (heap : List Alloc) := grid (4*w) 1 [dst.addr] heap
def writes (dst : Buffer) (t : Id w) := dst.field 4 (index t)

def gadget (b i : ℕ) := power 2013265921 (b % 2013265921) (i/1024)
def values (b : ℕ) (f : Values) (i : ℕ) :=
  (Table.sub (gadget b i : ZMod 2013265921) (f i)).val

structure Input (b w : ℕ) (dst : Buffer) (heap : List Alloc) (f : Values) : Prop where
  width : w ≤ 60
  admit : (launch w dst heap).Admits (kernel b)
  size : dst.Fits heap (4*w*1024)
  data : ∀ i < w*1024, dst.initialized ((launch w dst heap).init (kernel b)) 4 i (f i).val

variable {dst : Buffer} {heap : List Alloc} {f : Values}

theorem index_lt (t : Id w) : index t < w*1024 := by
  have hn : 0 < 4*w := by have := t.1.isLt; omega
  have := index_bound hn t
  omega

private theorem parameter {R : WriteSet} (h : Input b w dst heap f) (t : Id w)
    (ro : ∀ n i, R (.byte n none i)) :
    Param (4*w) 1 (kernel b) [dst.addr] heap t R 262144 dst.addr := by
  have := index_lt t
  refine arg0 (a := dst) (n₁ := "_ZN6sigaba4mp1215subtract_kernelEPj_param_0")
    (rest := []) t (h.size.ptr h.admit (by omega)) ro ?_ ?_ <;>
    unfold kernel <;> dsimp only <;> split_ifs <;> rfl

private theorem init (h : Input b w dst heap f) (t : Id w) (N : Mem)
    (ne : b%2013265921 ≠ 1) :
    let P := (launch w dst heap).prog (kernel b)
    ∃ z, Lane P t dst.outside P.init N (P.env t).start z blank ∧
      Abs z (if b%2013265921 = 0 then 16 else 36)
        (exitRegs (u dst.addr) (u (index t)) (gadget b (index t))) := by
  intro P
  have hw' := h.width
  have ptr := parameter (R := dst.outside) h t (fun _ _ _ e => by cases e)
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := kernel b) (args := [dst.addr]) (heap := heap) t (by omega) (by decide)
      (by unfold kernel; dsimp only; rw [ite_eq_right ne]; split <;> rfl)
  have hc : (P.env t).code = (kernel b).body := rfl
  have hw : (P.env t).window = 0 := window (args := [dst.addr]) (heap := heap) (kernel b) t
  let k := index t/1024
  have hi : index t < 2^32 := by have := index_lt t; omega
  have hk : k < 2^32 := by unfold k; omega
  let pos := low32 (u (t.1.val%(4*w)) * 256 + u t.2.val)
  have shiftEq : shrw 32 pos 10 = u k := by
    rw [show pos = _ from mad t hi,shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hi,
      Nat.shiftRight_eq_div_pow]
    rfl
  let flag : UInt64 := if k = 0 then 1 else 0
  have predEq : (if (shrw 32 pos 10).toNat % 2^32 = 0 then (1:UInt64) else 0) = flag := by
    rw [shiftEq,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hk]
  let regs : SymRegs := [(9,flag),(10,1),(8,u k),(3,u dst.addr),(7,u (index t))]
  have firstEight : (((kernel b).body.drop 0).take 8) = (subtract_kernel.body.take 8) := by
    unfold kernel
    dsimp only
    rw [ite_eq_right ne]
    split <;> rfl
  obtain ⟨a,r₁,ha⟩ := straight (R := dst.outside) (M := P.init) (N := N) hs hc hw 8
    [u dst.addr] regs (by rw [firstEight]; rfl)
    (by rw [firstEight]; exact ⟨ptr,congrArg some predEq,rfl,congrArg some shiftEq,rfl,
      congrArg some (mad t hi),trivial⟩)
  have small : b%2013265921 < 2^32 := by omega
  have pow : gadget b (index t) = powerLoop 2013265921 32 1 (b%2013265921) k := by
    have hlt := (powerLoop_spec (by decide : 0 < 2013265921) (by decide) 32 1
      (b%2013265921) k (by decide) small hk).2 (by decide)
    exact Nat.mod_eq_of_lt (hlt.trans (by decide))
  by_cases he : k = 0
  · obtain ⟨z,r₂,h₂⟩ := taken (R := dst.outside) (M := P.init) (N := N)
      ha hc (dest := if b%2013265921 = 0 then 16 else 36) (p := 9) (v := 1)
      (by unfold kernel; dsimp only; rw [ite_eq_right ne]; split <;> rfl)
      (congrArg some (show flag = 1 from ite_eq_left he)) (by decide)
    rw [pow,he]
    exact ⟨z,r₁.before r₂,h₂.sub (Live.sub (by live))⟩
  have hf : look regs 9 = some 0 := congrArg some (show flag = 0 from ite_eq_right he)
  unfold kernel at hc
  dsimp only at hc
  rw [ite_eq_right ne] at hc
  by_cases hz : b%2013265921 = 0
  · rw [ite_eq_left hz] at hc
    rw [ite_eq_left hz]
    have val : gadget b (index t) = 0 := by
      rw [gadget,power_eq (by decide) (by decide) small hk,hz,zero_pow he,Nat.zero_mod]
    rw [val]
    obtain ⟨c,r₂,h₂⟩ := fall (R := dst.outside) (M := P.init) (N := N)
      ha hc (dest := 16) (p := 9) rfl hf
    obtain ⟨d,r₃,h₃⟩ := straight (R := dst.outside) (M := P.init) (N := N)
      h₂ hc hw 1 [] (zeroRegs (u dst.addr) (u (index t)) 1 k) rfl (by live)
    obtain ⟨z,r,hz'⟩ := zeroLoop (R := dst.outside) (M := P.init) (N := N) h₃ hc hw hk he hk
    exact ⟨z,r₁.before (r₂.before (r₃.before r)),hz'⟩
  · rw [ite_eq_right hz] at hc
    rw [ite_eq_right hz,pow]
    obtain ⟨c,r₂,h₂⟩ := fall (R := dst.outside) (M := P.init) (N := N)
      ha hc (dest := 36) (p := 9) rfl hf
    obtain ⟨d,r₃,h₃⟩ := straight (R := dst.outside) (M := P.init) (N := N)
      h₂ hc hw 2 [] (loopRegs (u dst.addr) (u (index t)) 1 (b%2013265921) k) rfl (by
        refine Immediate.alu rfl ?_
        refine Immediate.alu (v := u (b%2013265921)) ?_ (by live)
        rw [Immediate.imm (by omega : b%2013265921 < 2^64)]
        rfl)
    obtain ⟨z,r,hz'⟩ := loop (R := dst.outside) (M := P.init) (N := N) h₃ hc hw
      hk (by decide) small he hk
    exact ⟨z,r₁.before (r₂.before (r₃.before r)),hz'⟩

private theorem lane (h : Input b w dst heap f) (t : Id w) :
    Done ((launch w dst heap).prog (kernel b)) t dst.outside (writes dst)
      (dst.image 4 (values b f)) := by
  let P := (launch w dst heap).prog (kernel b)
  have small := h.width
  have hi := index_lt t
  have hk : index t < 2^32 := by omega
  have hg : gadget b (index t) < 2013265921 :=
    power_lt (by decide) (by decide) (by omega) (by omega)
  have globals : ((kernel b).vars 0).vars.filter (fun x => x.space == Space.global) = [] := by
    unfold kernel
    dsimp only
    split_ifs <;> rfl
  have a := Buffer.load (R := fun l => dst.outside l ∨ written [writes dst t] l)
    h.size h.admit globals (.inl rfl) (by omega) t
    (fun _ e => .inr (.inl e)) (h.data _ hi)
  have c := Buffer.store (i := index t) h.size h.admit globals (.inl rfl) (by omega) t (values b f)
  have hu := (f (index t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (f (index t)).val < 2^64)] at a
  rw [show values b f (index t) = _ from (delta_eq hg _).symm] at c
  unfold addPtr at a c
  rw [← stride hk (by decide : 4 < 2^32)] at a c
  have hc : (P.env t).code = (kernel b).body := rfl
  have hw : (P.env t).window = 0 := window (args := [dst.addr]) (heap := heap) (kernel b) t
  have wr : written [writes dst t] = writes dst t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes dst t] l → ¬dst.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  by_cases unit : b%2013265921 = 1
  · have ck : kernel b = subtract_one_kernel := by simp [kernel,unit]
    have hs : Abs (P.env t).start 0 (Compiled.entry t false false) :=
      start (d := kernel b) (args := [dst.addr]) (heap := heap) t (by omega) (by decide)
        (by rw [ck]; rfl)
    rw [ck] at hc
    have g : gadget b (index t) = 1 := by
      rw [gadget,unit,power_eq (by decide) (by decide) (by decide) (by omega),one_pow]
      rfl
    rw [g] at c
    rw [← mad t hk] at a c
    have ptr := parameter (R := fun l => dst.outside l ∨ written [writes dst t] l)
      h t (fun _ _ => .inl (fun _ e => by cases e))
    obtain ⟨z,run,hz⟩ := Block.overwrite (P := P) (t := t) (R := dst.outside)
      (M := P.init) (N := dst.image 4 (values b f)) hs hc hw 13
      [u dst.addr,u (f (index t)).val] [writes dst t] [] rfl free
      ⟨fun _ _ e => e.elim,trivial⟩ ⟨ptr,a,c,trivial⟩
    rw [wr] at run
    exact done run hz hc rfl (fun _ => id)
  obtain ⟨q,boot,hq⟩ := init h t (dst.image 4 (values b f)) unit
  have pre : Lane P t (fun l => dst.outside l ∨ writes dst t l) P.init
      (dst.image 4 (values b f)) (P.env t).start q blank := Spec.inputs boot (fun _ => Or.inl)
  unfold kernel at hc
  dsimp only at hc
  rw [ite_eq_right unit] at hc
  split_ifs at hc hq
  all_goals
    obtain ⟨z,run,hz⟩ := Block.overwrite (P := P) (t := t) (R := dst.outside)
      (M := P.init) (N := dst.image 4 (values b f)) hq hc hw 10
      [u (f (index t)).val] [writes dst t] [] rfl free
      ⟨fun _ _ e => e.elim,trivial⟩ ⟨a,c,trivial⟩
    rw [wr] at run
    exact done (pre.before run) hz hc rfl (fun _ => id)

theorem execute (h : Input b w dst heap f) :
    Completed ((launch w dst heap).prog (kernel b)) (writes dst) (dst.image 4 (values b f)) := by
  have indep : independent (kernel b).body := by
    unfold kernel
    dsimp only
    split_ifs <;> exact of_decide_eq_true rfl
  apply complete (C := (kernel b).body) (fun _ => rfl) indep _ _ (lane h)
  · exact fun _ _ e => Buffer.apart e
  · intro u v _ hu hv
    have hx : 0 < 4*w := by have := index_lt u; omega
    have := row_bound hx u
    have := row_bound hx v
    exact lane_unique (Buffer.unique hu hv) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
