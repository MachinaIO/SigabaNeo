import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.IdentityDecodeMad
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

variable {w : ℕ}

/-- nvcc uses a shift and an add when the diagonal stride is a power
of two, and a single multiply-add otherwise. -/
def pitch (w : ℕ) := (w+1)*1024

private def shift (k : ℕ) : PInstr → PInstr
  | (g,.alu (.shl 32) d [.reg a,.imm 15]) =>
    (g,.alu (.shl 32) d [.reg a,.imm k])
  | i => i

private def fused (p : ℕ) : PInstr → PInstr
  | (g,.alu (.madLo 32) d [.reg a,.imm 23552,.reg r]) =>
    (g,.alu (.madLo 32) d [.reg a,.imm p,.reg r])
  | i => i

def code (w : ℕ) :=
  if 2^(pitch w).log2 = pitch w then identity_kernel.body.map (shift (pitch w).log2)
  else identity_mad_kernel.body.map (fused (pitch w))

def kernel (w : ℕ) : KDecoded := { identity_kernel with body := code w }

theorem binary : kernel 31 = identity_kernel := by rfl
theorem ternary : kernel 22 = identity_mad_kernel := by rfl

abbrev Id (w : ℕ) := Threads 4 w

def diag (t : Id w) := index t + row t * pitch w

/-- The two-dimensional tile has one distinct thread per coefficient
of each diagonal polynomial, even for a one-by-one Gram matrix. -/
theorem diag_eq (t : Id w) :
    diag t = index t + 1024*(row t*w + row t) := by
  unfold diag pitch
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 1024]

theorem diag_lt (t : Id w) : diag t < w*w*1024 := by
  have hx := index_bound (by decide) t
  have hy := row_bound (by decide) t
  have h := Nat.mul_le_mul_right w (show row t+1 ≤ w from hy)
  rw [Nat.succ_mul] at h
  rw [diag_eq]
  omega

private theorem mul_le {v : ℕ} (h : v ≤ 60) : v*v ≤ 3600 := Nat.mul_le_mul h h

private theorem shiftedIndex (hw : w ≤ 60) (t : Id w) {k : ℕ}
    (hk : k < 32) (eq : 2^k = pitch w) :
    low32 (low32 (u (t.1.val % 4) * 256 + u t.2.val) + shl32 (u (row t)) (u k)) =
      u (diag t) := by
  have hx := index_bound (by decide) t
  have hy := row_bound (by decide) t
  have size := mul_le hw
  have h := diag_lt t
  unfold diag at h ⊢
  rw [mad t (by omega),shl32,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega : k < 2^32),show k.min 32 = k from Nat.min_eq_left hk.le,Nat.shiftLeft_eq,eq,
    Nat.mod_eq_of_lt (by omega),← UInt64.ofNat_add,low32_ofNat (by omega)]

private theorem fusedIndex (hw : w ≤ 60) (t : Id w) :
    low32 (u (row t)*u (pitch w) + low32 (u (t.1.val % 4)*256+u t.2.val)) =
      u (diag t) := by
  have hx := index_bound (by decide) t
  have size := mul_le hw
  have h := diag_lt t
  rw [mad t (by omega),← UInt64.ofNat_mul,← UInt64.ofNat_add,Nat.add_comm]
  exact low32_ofNat (by unfold diag at h; omega)

abbrev Values := ℕ → ZMod 2013265921

def launch (w : ℕ) (gram : Buffer) (heap : List Alloc) := grid 4 w [gram.addr] heap
def writes (gram : Buffer) (t : Id w) := gram.field 4 (diag t)
def values (f : Values) (i : ℕ) := (increment (f i)).val

variable {gram : Buffer} {heap : List Alloc} {f : Values}

structure Input (w : ℕ) (gram : Buffer) (heap : List Alloc) (f : Values) : Prop where
  width : w ≤ 60
  admit : (launch w gram heap).Admits (kernel w)
  size : gram.Fits heap (4*(w*w*1024))
  data : ∀ t : Id w, gram.initialized ((launch w gram heap).init (kernel w)) 4 (diag t) (f (diag t)).val

private theorem lane (h : Input w gram heap f) (t : Id w) :
    Done ((launch w gram heap).prog (kernel w)) t gram.outside
      (writes gram) (gram.image 4 (values f)) := by
  have small := h.width
  have size := mul_le small
  have hd := diag_lt t
  let P := (launch w gram heap).prog (kernel w)
  have h₀ : Param 4 w (kernel w) [gram.addr] heap t
      (fun l => gram.outside l ∨ written [writes gram t] l) 262144 gram.addr :=
    arg0 (a := gram) (n₁ := "_ZN6sigaba4mp1215identity_kernelEPj_param_0") (rest := []) t
      (h.size.ptr h.admit (by omega)) (fun _ _ => .inl (fun _ nh => by cases nh)) rfl rfl
  have a := Buffer.load (R := fun l => gram.outside l ∨ written [writes gram t] l)
    h.size h.admit rfl (.inl rfl) (by omega) t
    (fun _ e => .inr (.inl e)) (h.data t)
  have c := Buffer.store (i := diag t) h.size h.admit rfl (.inl rfl) (by omega) t (values f)
  have hu := (f (diag t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (f (diag t)).val < 2^64)] at a
  rw [show values f (diag t) = _ from (inc_eq _).symm] at c
  unfold addPtr at a c
  rw [← stride (by omega : diag t < 2^32) (by decide : 4 < 2^32)] at a c
  have hs : Abs (P.env t).start 0 (Compiled.entry t false true) :=
    start (d := (kernel w)) (args := [gram.addr]) (heap := heap) t
      (by decide) (by omega) rfl
  have hc : (P.env t).code = (kernel w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [gram.addr]) (heap := heap) (kernel w) t
  have wr : written [writes gram t] = writes gram t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes gram t] l → ¬gram.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  have finish (n : ℕ) {C : List PInstr} (hc' : (P.env t).code = C)
      (len : ((C.drop 0).take n).length = n) (last : C[0+n]? = some (none,.exit))
      (ok : evaluate true (P.env t) gram.outside P.init (gram.image 4 (values f))
        ((C.drop 0).take n) (Compiled.entry t false true)
        [u gram.addr,u (f (diag t)).val] [writes gram t] (fun σ => Live σ [])) :
      Done P t gram.outside (writes gram) (gram.image 4 (values f)) := by
    obtain ⟨z,run,hz⟩ := Block.overwrite (P := P) (t := t) (R := gram.outside)
      (C := C) (M := P.init) (N := gram.image 4 (values f)) hs hc' hw n
      [u gram.addr,u (f (diag t)).val] [writes gram t] [] len free
      ⟨fun _ _ e => e.elim,trivial⟩ ok
    rw [wr] at run
    exact done run hz hc' last (fun _ => id)
  change (P.env t).code = code w at hc
  have capacity : pitch w < 2^32 := by unfold pitch; omega
  unfold code at hc
  split at hc
  · rename_i eq
    have hk : (pitch w).log2 < 32 := (Nat.log2_lt (by unfold pitch; omega)).mpr capacity
    rw [← shiftedIndex h.width t hk eq] at a c
    refine finish 16 hc rfl rfl ⟨h₀,?_⟩
    iterate 6 refine Immediate.alu rfl ?_
    refine Immediate.alu (v := shl32 (u (row t)) (u (pitch w).log2)) ?_ ⟨a,c,trivial⟩
    rw [Immediate.regImm (r := 10) (x := u (row t)) rfl (by omega : (pitch w).log2 < 2^64)]
    rfl
  · rw [← fusedIndex h.width t] at a c
    refine finish 15 hc rfl rfl ⟨h₀,?_⟩
    iterate 6 refine Immediate.alu rfl ?_
    refine Immediate.alu (v := low32 (u (row t)*u (pitch w) +
      low32 (u (t.1.val % 4)*256+u t.2.val))) ?_ ⟨a,c,trivial⟩
    rw [Immediate.regImmReg (r := 10) (x := u (row t)) (s := 9)
      (y := low32 (u (t.1.val % 4)*256+u t.2.val)) rfl (by omega : pitch w < 2^64) rfl]
    rfl

theorem execute (h : Input w gram heap f) :
    Completed ((launch w gram heap).prog (kernel w)) (writes gram)
      (gram.image 4 (values f)) := by
  have hi : independent (kernel w).body := by
    change independent (code w) = true
    unfold code
    split <;> exact of_decide_eq_true rfl
  apply complete (C := (kernel w).body) (fun _ => rfl) hi _ _ (lane h)
  · exact fun _ _ hh => Buffer.apart hh
  · intro u v _ hu hv
    have e : diag u = diag v := Buffer.unique hu hv
    have := index_bound (by decide) u
    have := index_bound (by decide) v
    unfold diag at e
    have hp : pitch w ≥ 1024 := by unfold pitch; omega
    have hr : row u = row v := by
      rcases lt_trichotomy (row u) (row v) with h|h|h
      · have a := Nat.mul_le_mul_right (pitch w) (show row u+1 ≤ row v from h)
        rw [Nat.succ_mul] at a
        omega
      · exact h
      · have a := Nat.mul_le_mul_right (pitch w) (show row v+1 ≤ row u from h)
        rw [Nat.succ_mul] at a
        omega
    rw [hr] at e
    exact lane_unique (by omega) hr

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
