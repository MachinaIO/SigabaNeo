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

open Recovery WorkLayout

abbrev Id (w : ℕ) := Threads (4*w) 11
abbrev Group (w : ℕ) := Fin ((4*w)*11*1)

def launch (w : ℕ) (draw work : Buffer) (heap : List Alloc) := grid (4*w) 11 [draw.addr,work.addr] heap
abbrev machine (base w : ℕ) (draw work : Buffer) (heap : List Alloc) := (launch w draw work heap).prog (kernel base w)

structure Data where
  image : ℕ → ℤ
  digit : ℕ → ℕ → ZMod 2013265921

def Data.terms (f : Data) (w : ℕ) : Terms := fun c j =>
  let i := c%(4*w)*256+j
  centered (f.digit i (c/(4*w))).val * f.image i

variable {base w : ℕ}

def keep (work : Buffer) (c : Group w) : SymRegs :=
  [(8,u (c.val%(4*w))),(12,u (c.val/(4*w))),(16,u work.addr)]

structure Input (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (f : Data) : Prop where
  width : w ≤ 60
  admit : (launch w draw work heap).Admits (kernel base w)
  proposal : draw.Fits heap (16*(imageIndex w+w*1024))
  target : work.Fits heap (16*(pitch base w+(44*w)))
  aligned : draw.addr%16 = 0
  apart : draw.slot ≠ work.slot
  image : ∀ i < w*1024, available draw (machine base w draw work heap).init (imageIndex w+i) (f.image i)
  digit : ∀ i < w*1024, ∀ j < 11,
    work.initialized (machine base w draw work heap).init 4 (Digits.address i j) (f.digit i j).val

variable {draw work : Buffer} {heap : List Alloc} {f : Data}

def loaded (work : Buffer) (f : Data) (t : Id w) : SymRegs :=
  [(27,u (lo (centered (f.digit (index t) (row t)).val))),
   (25,u (lo (f.image (index t)))),(26,u (hi (f.image (index t))))] ++ pins ports t.2.val (keep work t.1)

theorem boot (h : Input base w draw work heap f) (t : Id w) (N : Mem) :
    let P := machine base w draw work heap
    ∃ s, Lane P t (source (pitch base w) work) P.init N (P.env t).start s blank ∧ Abs s 23 (loaded work f t) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param (4*w) 11 (kernel base w) args heap t (source (pitch base w) work) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1,array]) t
      (h.proposal.ptr h.admit (by unfold imageIndex; omega)) (fun _ _ => trivial) rfl rfl
  have h₁ : Param (4*w) 11 (kernel base w) args heap t (source (pitch base w) work) 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1210dot_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := [array]) t
      (h.target.ptr h.admit (by have := proposal_le base w;omega)) (fun _ _ => trivial) rfl rfl
  have hb := WorkLayout.index_lt t
  have limit := index_limit h.width t
  have wid := h.width
  have pos : 0 < 4*w := by omega
  have hj : row t < 11 := row_bound pos t
  have hl := Digits.address_pitch base hb hj
  have size := pitch_le base wid
  have hs : Abs (P.env t).start 0 (Compiled.entry t true true) :=
    start (d := (kernel base w)) (args := args) (heap := heap) t (by omega) (by decide) rfl
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) (kernel base w) t
  have addr := locate_eq limit hj
  let x := f.digit (index t) (row t)
  have rd := Buffer.load (i := Digits.address (index t) (row t)) (v := x.val) (R := source (pitch base w) work) h.target h.admit rfl (.inl rfl) (by omega) t
    (source_main (by omega)) (h.digit _ hb _ hj)
  have rv := saved_vector (start := pitch base w) h.width h.proposal h.admit rfl h.aligned h.apart hb t (h.image _ hb)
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
  exact straight (P := P) (t := t) (R := source (pitch base w) work) (M := P.init) (N := N) hs hc hw 23 [u draw.addr,u work.addr,u x.val,
    u (lo (f.image (index t))),u (hi (f.image (index t)))] (loaded work f t) rfl
    ⟨h₀,h₁,rd,rfl,rv,congrArg some cen,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
