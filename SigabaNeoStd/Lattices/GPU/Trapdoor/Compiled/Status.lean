import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Center32
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reconstruct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FinishKernel

/-!
# Status and operand loads in the finish kernel

Both compiled bodies share the first thirteen instructions and the
clearing path. The launch covers every output word of the profile. Only
the first 136 rows are read from the workspace. The second residue is
read one workspace stride after the first.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

theorem plus (p : ℤ) (x : ZMod 2013265921) :
    (u ((p % 2^64).toNat) + center (u x.val)).toNat = ((p + centered x.val) % 2^64).toNat := by
  rw [UInt64.toNat_add, center_eq, toNat_ofNat_lt (by omega)]
  omega

/-- The compiled two-prime recovery, added to a stored proposal word. -/
theorem plusBoth (p : ℤ) (x : ZMod 2013265921) (y : ZMod 1811939329) :
    (Digits.Advance.signed (Digits.Advance.combine (u x.val) (u y.val)) +
      u ((p % 2^64).toNat)).toNat = ((p + recover x.val y.val) % 2^64).toNat := by
  rw [Digits.Advance.signed_eq x.val_lt y.val_lt]
  change (Digits.word64 (recover x.val y.val) + Digits.word64 p).toNat = _
  rw [Digits.Advance.word_add]
  exact toNat_ofNat_lt (by omega)

abbrev Id (w : ℕ) := Threads (4*(136+w)) 1

def launch (w : ℕ) (draw work out : Buffer) (heap : List Alloc) :=
  grid (4*(136+w)) 1 [draw.addr,work.addr,out.addr] heap

structure Data where
  status : ℕ
  proposal : ℕ → ℤ
  upper : ℕ → ZMod 2013265921
  aux : ℕ → ZMod 1811939329

def Data.value (f : Data) (base w i : ℕ) :=
  if f.status = 0 then
    ((f.proposal i + finish base w (f.upper i).val (f.aux i).val) % 2^64).toNat
  else 0

def reads (w : ℕ) (out : Buffer) (l : Loc) := out.outside l ∨ out.field 4 (ap w) l

def writes {w : ℕ} (out : Buffer) (f : Data) (t : Id w) (l : Loc) :=
  (f.status ≠ 0 ∨ index t < 139264) ∧ out.field 8 (index t) l

/-- Number of 32-bit workspace words below the last residue that is read. -/
def span (base w : ℕ) := if corrections base w = 1 then 139264 else pitch base w+139264

theorem span_le (base w : ℕ) : 139264 ≤ span base w := by
  unfold span
  split <;> omega

theorem span_eq {base w : ℕ} (hc : corrections base w ≠ 1) :
    span base w = pitch base w+139264 := ite_eq_right hc

/-- Admissible placement of the three operands of a launch of the body `K`. -/
structure Site (K : KDecoded) (base w : ℕ) (draw work out : Buffer) (heap : List Alloc) :
    Prop where
  width : w ≤ 60
  admit : (launch w draw work out heap).Admits K
  source : draw.Fits heap (8*((136+w)*1024))
  input : work.Fits heap (4*span base w)
  target : out.Fits heap (8*((136+w)*1024)+4)
  apart : draw.slot ≠ out.slot ∧ work.slot ≠ out.slot

/-- Contents of the operands on entry. The second residue is present only
in a profile with two corrections. -/
structure Feed (K : KDecoded) (base w : ℕ) (draw work out : Buffer) (heap : List Alloc)
    (f : Data) : Prop extends Site K base w draw work out heap where
  status : out.initialized ((launch w draw work out heap).init K) 4 (ap w) f.status
  proposal : f.status = 0 → ∀ i < 139264,
    draw.initialized ((launch w draw work out heap).init K) 8 i ((f.proposal i % 2^64).toNat)
  product : f.status = 0 → ∀ i < 139264,
    work.initialized ((launch w draw work out heap).init K) 4 i (f.upper i).val
  second : f.status = 0 → corrections base w ≠ 1 → ∀ i < 139264,
    work.initialized ((launch w draw work out heap).init K) 4 (pitch base w+i) (f.aux i).val

abbrev Placement (base w : ℕ) (draw work out : Buffer) (heap : List Alloc) :=
  Site (kernel base w) base w draw work out heap

abbrev Input (base w : ℕ) (draw work out : Buffer) (heap : List Alloc) (f : Data) :=
  Feed (kernel base w) base w draw work out heap f

abbrev machine (base w : ℕ) (draw work out : Buffer) (heap : List Alloc) :=
  (launch w draw work out heap).prog (kernel base w)

variable {two : Bool} {base w : ℕ} {draw work out : Buffer} {heap : List Alloc} {f : Data}

/-- A launch of either compiled body. -/
abbrev run (two : Bool) (base w : ℕ) (draw work out : Buffer) (heap : List Alloc) :=
  (launch w draw work out heap).prog (variant two base w)

def test (x : ℕ) : UInt64 := if x = 0 then 1 else 0

def after {w : ℕ} (draw work out : Buffer) (f : Data) (t : Id w) : SymRegs :=
  [(15,addPtr out.addr (8*index t)),(13,u (index t)),(12,test f.status),
   (9,u (index t)),(4,u work.addr),(3,u draw.addr)]

private theorem statusTest {s : ℕ} (hs : s < 2^32) :
    (if (u s).toNat % 2^32 = 0 then (1:UInt64) else 0) = test s := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hs]
  rfl

theorem index_lt (t : Id w) : index t < (136+w)*1024 := by
  have := index_bound (by omega) t
  omega

set_option hygiene false in
/-- The thirteen entry instructions of one of the two bodies. -/
local macro "enter " two:term : tactic => `(tactic| (
  have h₀ : Param (4*(136+w)) 1 (variant $two base w) args heap t (reads w out) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (rest := [param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1" 1,
        param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2" 2]) t
      (h.source.ptr h.admit (by omega)) ro rfl rfl
  have h₁ : Param (4*(136+w)) 1 (variant $two base w) args heap t (reads w out) 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (n₂ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1")
      (rest := [param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2" 2]) t
      (h.input.ptr h.admit (by omega)) ro rfl rfl
  have h₂ : Param (4*(136+w)) 1 (variant $two base w) args heap t (reads w out) 786432 out.addr :=
    arg2 (a := out) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (n₂ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1")
      (n₃ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2") (rest := []) t
      (h.target.ptr h.admit (by omega)) ro rfl rfl
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := variant $two base w) (args := args) (heap := heap) t (by omega) (by decide) rfl
  have hc : (P.env t).code = (variant $two base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := args) (heap := heap) (variant $two base w) t
  have hr := Buffer.load (R := reads w out) h.target h.admit rfl (.inl rfl) (by omega)
    t (fun _ e => .inr e) h.status
  rw [← toNat_ofNat_lt (by omega : f.status < 2^64),addPtr,← off_eq] at hr
  exact straight hs hc hw 13 [u draw.addr,u work.addr,u out.addr,u f.status]
    (after draw work out f t) rfl
    ⟨h₀,h₁,h₂,hr,congrArg some addr,congrArg some val,congrArg some (statusTest hv),
      congrArg some (mad t hi),rfl,rfl,trivial⟩))

theorem boot (h : Feed (variant two base w) base w draw work out heap f) (t : Id w) (M : Mem) :
    let P := run two base w draw work out heap
    ∃ z, Lane P t (reads w out) P.init M (P.env t).start z blank ∧
      Abs z 13 (after draw work out f t) := by
  intro P
  let args := [draw.addr,work.addr,out.addr]
  have wid := h.width
  have size := span_le base w
  have place : ap w = 2*((136+w)*1024) := rfl
  have ro : ∀ n i, reads w out (.byte n none i) := fun _ _ => .inl (fun _ nh => by cases nh)
  have hv : f.status < 2^32 := h.status.1
  have hl := index_lt t
  have hi : index t < 2^32 := by omega
  let pos := low32 (u (t.1.val % (4*(136+w))) * 256 + u t.2.val)
  have addr : u out.addr + wide pos (u 8) = addPtr out.addr (8*index t) := by
    rw [show pos = _ from mad t hi, stride hi (by decide : 8 < 2^32)]
    rfl
  have val : low32 pos = u (index t) := by rw [show pos = _ from mad t hi,low32_ofNat hi]
  cases two
  · enter false
  · enter true

theorem free (t : Id w) (l : Loc) (h : out.field 8 (index t) l) : ¬reads w out l := by
  rintro (he|he)
  · exact Buffer.apart h he
  · obtain ⟨j,hj,hj'⟩ := h
    obtain ⟨k,hk,hk'⟩ := he
    have := (Loc.heap.inj (hj'.symm.trans hk')).2
    have := index_lt t
    have place : ap w = 2*((136+w)*1024) := rfl
    omega

theorem loads {i : ℕ} (h : Feed (variant two base w) base w draw work out heap f)
    (hf : f.status = 0) (hi : i < 139264) (t : Id w) :
    let P := run two base w draw work out heap
    Load (P.env t) (reads w out) P.init (.sp .global) 4 (u work.addr + shl64 (u i) 2).toNat
      (u (f.upper i).val).toNat ∧
    Load (P.env t) (reads w out) P.init (.sp .global) 8 (u draw.addr + shl64 (u i) 3).toNat
      (u ((f.proposal i % 2^64).toNat)).toNat := by
  have hx := (f.upper i).val_lt
  have quad : shl64 (u i) 2 = u (4*i) := by
    rw [shl64,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]
    change u (i * 4 % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm i 4]
  have three : shl64 (u i) 3 = u (8*i) := shl64_ofNat (by omega)
  have eq : (u ((f.proposal i % 2^64).toNat)).toNat = (f.proposal i % 2^64).toNat :=
    toNat_ofNat_lt (by omega)
  have size := span_le base w
  rw [quad,three, toNat_ofNat_lt (by omega : (f.upper i).val < 2^64), eq]
  cases two
  all_goals exact ⟨Buffer.load h.input h.admit rfl (.inl rfl) (by omega)
      t (fun _ e => .inl (Buffer.disjoint h.apart.2 e)) (h.product hf i hi),
    Buffer.load h.source h.admit rfl (.inr rfl) (by omega)
      t (fun _ e => .inl (Buffer.disjoint h.apart.1 e)) (h.proposal hf i hi)⟩

/-- The second residue is read at the workspace stride. -/
theorem loadAux {i : ℕ} (h : Feed (variant true base w) base w draw work out heap f)
    (hc : corrections base w ≠ 1) (hf : f.status = 0) (hi : i < 139264) (t : Id w) :
    let P := run true base w draw work out heap
    Load (P.env t) (reads w out) P.init (.sp .global) 4
      (off (u work.addr + shl64 (u i) 2) (4*pitch base w)).toNat (u (f.aux i).val).toNat := by
  have hx := (f.aux i).val_lt
  have size := pitch_le base h.width
  have quad : shl64 (u i) 2 = u (4*i) := by
    rw [shl64,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]
    change u (i * 4 % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm i 4]
  have at' : off (u work.addr + u (4*i)) (4*pitch base w) =
      addPtr work.addr (4*(pitch base w+i)) := by
    rw [off_eq,addPtr,UInt64.add_assoc,← UInt64.ofNat_add]
    congr 2
    omega
  rw [quad,at',toNat_ofNat_lt (by omega : (f.aux i).val < 2^64)]
  exact Buffer.load h.input h.admit rfl (.inl rfl) (by rw [span_eq hc]; omega)
    t (fun _ e => .inl (Buffer.disjoint h.apart.2 e)) (h.second hf hc i hi)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
