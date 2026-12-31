import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotAddress

/-!
# All loads and the centered digit in the compiled dot product
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 265000

open Recovery

abbrev Id := Threads 124 11
abbrev Group := Fin (124*11*1)

def launch (draw work : Buffer) (heap : List Alloc) := grid 124 11 [draw.addr,work.addr] heap
abbrev machine (draw work : Buffer) (heap : List Alloc) := (launch draw work heap).prog dot_kernel

structure Data where
  image : ℕ → ℤ
  digit : ℕ → ℕ → ZMod 2013265921

def Data.terms (f : Data) : Terms := fun c j =>
  let i := c%124*256+j
  centered (f.digit i (c/124)).val * f.image i

def keep (work : Buffer) (c : Group) : SymRegs :=
  [(8,u (c.val%124)),(12,u (c.val/124)),(16,u work.addr)]

structure Input (draw work : Buffer) (heap : List Alloc) (f : Data) : Prop where
  admit : (launch draw work heap).Admits dot_kernel
  proposal : draw.Fits heap (16*(85760+31744))
  target : work.Fits heap (16*(349184+1364))
  aligned : draw.addr%16 = 0
  apart : draw.slot ≠ work.slot
  image : ∀ i < 31744, available draw (machine draw work heap).init (85760+i) (f.image i)
  digit : ∀ i < 31744, ∀ j < 11,
    work.initialized (machine draw work heap).init 4 (Digits.address i j) (f.digit i j).val

variable {draw work : Buffer} {heap : List Alloc} {f : Data}

def loaded (work : Buffer) (f : Data) (t : Id) : SymRegs :=
  [(27,u (lo (centered (f.digit (index t) (row t)).val))),
   (25,u (lo (f.image (index t)))),(26,u (hi (f.image (index t))))] ++ pins ports t.2.val (keep work t.1)

theorem boot (h : Input draw work heap f) (t : Id) (N : Mem) :
    let P := machine draw work heap
    ∃ s, Lane P t (source work) P.init N (P.env t).start s blank ∧ Abs s 23 (loaded work f t) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param 124 11 dot_kernel args heap t (source work) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1,array]) t
      (h.proposal.ptr h.admit (by decide)) (fun _ _ => trivial) rfl rfl
  have h₁ : Param 124 11 dot_kernel args heap t (source work) 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := [array]) t
      (h.target.ptr h.admit (by decide)) (fun _ _ => trivial) rfl rfl
  have hb : index t < 31744 := index_bound (by decide) t
  have hj : row t < 11 := row_bound (by decide) t
  have hl := Digits.address_lt hb hj
  have hs : Abs (P.env t).start 0 (Compiled.entry t true true) :=
    start (d := dot_kernel) (args := args) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = dot_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) dot_kernel t
  have addr := locate_eq hb hj
  let x := f.digit (index t) (row t)
  have rd := Buffer.load (i := Digits.address (index t) (row t)) (v := x.val) (R := source work) h.target h.admit rfl (.inl rfl) (by omega) t
    (source_main (by omega)) (h.digit _ hb _ hj)
  have rv := saved_vector h.proposal h.admit rfl h.aligned h.apart hb t (h.image _ hb)
  have hl' := mad t (by omega : index t < 2^32)
  unfold locate at addr
  rw [addPtr,← stride (by omega : Digits.address (index t) (row t) < 2^32) (by decide : 4 < 2^32),
    ← addr,← hl'] at rd
  have hx : x.val < 2^64 := lt_trans x.val_lt (by decide)
  rw [← toNat_ofNat_lt hx] at rd
  rw [← hl'] at rv
  have cen : center (u x.val) = u (lo (centered x.val)) := by
    apply UInt64.toNat_inj.mp
    rw [center_eq,word_lo]
    rfl
  exact straight (P := P) (t := t) (R := source work) (M := P.init) (N := N) hs hc hw 23 [u draw.addr,u work.addr,u x.val,
    u (lo (f.image (index t))),u (hi (f.image (index t)))] (loaded work f t) rfl
    ⟨h₀,h₁,rd,rfl,rv,congrArg some cen,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
