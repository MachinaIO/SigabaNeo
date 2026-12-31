import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeIdentity
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Gram

/-!
# The diagonal update in the compiled Gram kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

def inc (z : UInt64) :=
  let b : UInt64 := if z.toNat % 2^32 = 2013265920 then 1 else 0
  if b = 0 then low32 (z+1) else 0

theorem inc_eq (z : ZMod 2013265921) : (inc (u z.val)).toNat = (increment z).val := by
  have hz := z.val_lt
  rw [inc, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega : z.val < 2^32), increment]
  split
  · rfl
  · change (low32 (u z.val + u 1)).toNat = _
    rw [← UInt64.ofNat_add, low32_ofNat (by omega), toNat_ofNat_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]

abbrev Id := Threads 4 31

def diag (t : Id) := index t + row t * 32768

theorem diag_eq (t : Id) :
    low32 (low32 (u (t.1.val % 4) * 256 + u t.2.val) + shl32 (u (row t)) 15) = u (diag t) := by
  have hx := index_bound (by decide) t
  have hy := row_bound (by decide) t
  rw [mad t (by omega), shl32, toNat_ofNat_lt (by omega), Nat.shiftLeft_eq]
  change low32 (u (index t) + u (row t * 32768 % 2^32)) = _
  rw [Nat.mod_eq_of_lt (by omega), ← UInt64.ofNat_add, low32_ofNat (by omega)]
  rfl

abbrev Values := ℕ → ZMod 2013265921

def launch (gram : Buffer) (heap : List Alloc) := grid 4 31 [gram.addr] heap
def writes (gram : Buffer) (t : Id) := gram.field 4 (diag t)
def values (f : Values) (i : ℕ) := (increment (f i)).val

variable {gram : Buffer} {heap : List Alloc} {f : Values}

structure Input (gram : Buffer) (heap : List Alloc) (f : Values) : Prop where
  admit : (launch gram heap).Admits identity_kernel
  size : gram.Fits heap (4*31*31*1024)
  data : ∀ t, gram.initialized ((launch gram heap).init identity_kernel) 4 (diag t) (f (diag t)).val

private theorem lane (h : Input gram heap f) (t : Id) :
    Done ((launch gram heap).prog identity_kernel) t gram.outside
      (writes gram) (gram.image 4 (values f)) := by
  let P := (launch gram heap).prog identity_kernel
  have h₀ : Param 4 31 identity_kernel [gram.addr] heap t
      (fun l => gram.outside l ∨ written [writes gram t] l) 262144 gram.addr :=
    arg0 (a := gram) (n₁ := "_ZN6sigaba4mp1215identity_kernelEPj_param_0") (rest := []) t
      (h.size.ptr h.admit (by decide)) (fun _ _ => .inl (fun _ nh => by cases nh)) rfl rfl
  have hd : diag t < 31*31*1024 := by
    have := index_bound (by decide) t
    have := row_bound (by decide) t
    unfold diag
    omega
  have a := Buffer.load (R := fun l => gram.outside l ∨ written [writes gram t] l)
    h.size h.admit rfl (.inl rfl) (by omega) t
    (fun _ e => .inr (.inl e)) (h.data t)
  have c := Buffer.store (i := diag t) h.size h.admit rfl (.inl rfl) (by omega) t (values f)
  have hu := (f (diag t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (f (diag t)).val < 2^64)] at a
  rw [show values f (diag t) = _ from (inc_eq _).symm] at c
  unfold addPtr at a c
  rw [← stride (by omega : diag t < 2^32) (by decide : 4 < 2^32), ← diag_eq t] at a c
  have hs : Abs (P.env t).start 0 (Compiled.entry t false true) :=
    start (d := identity_kernel) (args := [gram.addr]) (heap := heap) t
      (by decide) (by decide) rfl
  have hc : (P.env t).code = identity_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [gram.addr]) (heap := heap) identity_kernel t
  have wr : written [writes gram t] = writes gram t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes gram t] l → ¬gram.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  obtain ⟨z,run,hz⟩ := Block.overwrite (P := P) (t := t) (R := gram.outside)
    (C := identity_kernel.body) (M := P.init) (N := gram.image 4 (values f))
    hs hc hw 16 [u gram.addr,u (f (diag t)).val] [writes gram t] [] rfl free
    ⟨fun _ _ e => e.elim,trivial⟩ ⟨h₀,a,c,trivial⟩
  rw [wr] at run
  exact done run hz hc rfl (fun _ => id)

theorem execute (h : Input gram heap f) :
    Completed ((launch gram heap).prog identity_kernel) (writes gram)
      (gram.image 4 (values f)) := by
  apply complete (C := identity_kernel.body) (fun _ => rfl) (by decide) _ _ (lane h)
  · exact fun _ _ hh => Buffer.apart hh
  · intro u v _ hu hv
    have e : diag u = diag v := Buffer.unique hu hv
    have := index_bound (by decide) u
    have := index_bound (by decide) v
    unfold diag at e
    exact lane_unique (by omega) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
