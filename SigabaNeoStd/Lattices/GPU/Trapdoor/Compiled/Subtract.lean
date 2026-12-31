import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Power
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

abbrev Id := Threads 124 1
abbrev Values := ℕ → ZMod 2013265921

def launch (dst : Buffer) (heap : List Alloc) := grid 124 1 [dst.addr] heap
def writes (dst : Buffer) (t : Id) := dst.field 4 (index t)

def gadget (i : ℕ) := power 2013265921 2 (i/1024)
def values (f : Values) (i : ℕ) := (Table.sub (gadget i : ZMod 2013265921) (f i)).val

structure Input (dst : Buffer) (heap : List Alloc) (f : Values) : Prop where
  admit : (launch dst heap).Admits subtract_kernel
  size : dst.Fits heap (4*31*1024)
  data : ∀ i < 31*1024, dst.initialized ((launch dst heap).init subtract_kernel) 4 i (f i).val

variable {dst : Buffer} {heap : List Alloc} {f : Values}

private theorem init (h : Input dst heap f) (t : Id) (N : Mem) :
    let P := (launch dst heap).prog subtract_kernel
    ∃ z, Lane P t dst.outside P.init N (P.env t).start z blank ∧
      Abs z 36 (exitRegs (u dst.addr) (u (index t)) (gadget (index t))) := by
  intro P
  have ptr : Param 124 1 subtract_kernel [dst.addr] heap t dst.outside 262144 dst.addr :=
    arg0 (a := dst) (n₁ := "_ZN6sigaba4mp1215subtract_kernelEPj_param_0") (rest := []) t
      (h.size.ptr h.admit (by decide)) (fun _ _ _ e => by cases e) rfl rfl
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := subtract_kernel) (args := [dst.addr]) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = subtract_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [dst.addr]) (heap := heap) subtract_kernel t
  let k := index t/1024
  have hi : index t < 2^32 := (index_bound (by decide) t).trans (by decide)
  have hk : k < 2^32 := by unfold k; omega
  let pos := low32 (u (t.1.val%124) * 256 + u t.2.val)
  have shiftEq : shrw 32 pos 10 = u k := by
    rw [show pos = _ from mad t hi,shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hi,
      Nat.shiftRight_eq_div_pow]
    rfl
  let flag : UInt64 := if k = 0 then 1 else 0
  have predEq : (if (shrw 32 pos 10).toNat % 2^32 = 0 then (1:UInt64) else 0) = flag := by
    rw [shiftEq,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hk]
  let regs : SymRegs := [(9,flag),(10,1),(8,u k),(3,u dst.addr),(7,u (index t))]
  obtain ⟨a,r₁,ha⟩ := straight (R := dst.outside) (M := P.init) (N := N) hs hc hw 8
    [u dst.addr] regs rfl ⟨ptr,congrArg some predEq,rfl,congrArg some shiftEq,rfl,
      congrArg some (mad t hi),trivial⟩
  have pow : gadget (index t) = powerLoop 2013265921 32 1 2 k := by
    have hlt := (powerLoop_spec (by decide : 0 < 2013265921) (by decide) 32 1 2 k
      (by decide) (by decide) hk).2 (by decide)
    exact Nat.mod_eq_of_lt (hlt.trans (by decide))
  rw [pow]
  by_cases he : k = 0
  · obtain ⟨z,r₂,h₂⟩ := taken (R := dst.outside) (M := P.init) (N := N)
      ha hc (dest := 36) (p := 9) (v := 1) rfl
      (congrArg some (show flag = 1 from ite_eq_left he)) (by decide)
    rw [he]
    exact ⟨z,r₁.before r₂,h₂.sub (Live.sub (by live))⟩
  · obtain ⟨c,r₂,h₂⟩ := fall (R := dst.outside) (M := P.init) (N := N)
      ha hc (dest := 36) (p := 9) rfl (congrArg some (show flag = 0 from ite_eq_right he))
    obtain ⟨d,r₃,h₃⟩ := straight (R := dst.outside) (M := P.init) (N := N)
      h₂ hc hw 2 [] (loopRegs (u dst.addr) (u (index t)) 1 2 k) rfl (by live)
    obtain ⟨z,r,hz⟩ := loop (R := dst.outside) (M := P.init) (N := N) h₃ hc hw
      hk (by decide) (by decide) he hk
    exact ⟨z,r₁.before (r₂.before (r₃.before r)),hz⟩

private theorem lane (h : Input dst heap f) (t : Id) :
    Done ((launch dst heap).prog subtract_kernel) t dst.outside (writes dst)
      (dst.image 4 (values f)) := by
  let P := (launch dst heap).prog subtract_kernel
  obtain ⟨b,boot,hb⟩ := init h t (dst.image 4 (values f))
  have hi : index t < 31*1024 := index_bound (by decide) t
  have hk : index t < 2^32 := by omega
  have hg : gadget (index t) < 2013265921 :=
    power_lt (by decide) (by decide) (by decide) (by omega)
  have a := Buffer.load (R := fun l => dst.outside l ∨ written [writes dst t] l)
    h.size h.admit rfl (.inl rfl) (by omega) t
    (fun _ e => .inr (.inl e)) (h.data _ hi)
  have c := Buffer.store (i := index t) h.size h.admit rfl (.inl rfl) (by omega) t (values f)
  have hu := (f (index t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (f (index t)).val < 2^64)] at a
  rw [show values f (index t) = _ from (delta_eq hg _).symm] at c
  unfold addPtr at a c
  rw [← stride hk (by decide : 4 < 2^32)] at a c
  have hc : (P.env t).code = subtract_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [dst.addr]) (heap := heap) subtract_kernel t
  have wr : written [writes dst t] = writes dst t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes dst t] l → ¬dst.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  obtain ⟨z,run,hz⟩ := Block.overwrite (P := P) (t := t) (R := dst.outside)
    (C := subtract_kernel.body) (M := P.init) (N := dst.image 4 (values f))
    hb hc hw 10 [u (f (index t)).val] [writes dst t] [] rfl free
    ⟨fun _ _ e => e.elim,trivial⟩ ⟨a,c,trivial⟩
  rw [wr] at run
  have pre : Lane P t (fun l => dst.outside l ∨ writes dst t l) P.init
      (dst.image 4 (values f)) (P.env t).start b blank :=
    Spec.inputs boot (fun _ => Or.inl)
  exact done (pre.before run) hz hc rfl (fun _ => id)

theorem execute (h : Input dst heap f) :
    Completed ((launch dst heap).prog subtract_kernel) (writes dst) (dst.image 4 (values f)) := by
  apply complete (C := subtract_kernel.body) (fun _ => rfl) (by decide) _ _ (lane h)
  · exact fun _ _ e => Buffer.apart e
  · intro u v _ hu hv
    have := row_bound (by decide) u
    have := row_bound (by decide) v
    exact lane_unique (Buffer.unique hu hv) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
