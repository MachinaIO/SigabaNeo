import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.StoreVector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceInput

/-!
# Inputs of norm_v_kernel and the two-prime lift of each coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Recovery WorkLayout

abbrev Id (w : ℕ) := Threads (4*w) 1
abbrev Group (w : ℕ) := Fin ((4*w)*1*1)

def launch (w : ℕ) (draw work : Buffer) (heap : List Alloc) := grid (4*w) 1 [draw.addr,work.addr] heap
abbrev machine (base w : ℕ) (draw work : Buffer) (heap : List Alloc) := (launch w draw work heap).prog (kernel base w)

structure Data where
  main : ℕ → ZMod 2013265921
  aux : ℕ → ZMod 1811939329

def Data.image (f : Data) (i : ℕ) := recover (f.main i).val (f.aux i).val

def Data.terms (f : Data) (w : ℕ) : Terms := fun c j =>
  let x := f.image (c%(4*w)*256+j)
  x*x

def keep {w : ℕ} (c : Group w) : SymRegs := [(1,u (c.val%(4*w)))]

structure Input (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (f : Data) : Prop where
  width : w ≤ 60
  admit : (launch w draw work heap).Admits (kernel base w)
  proposal : draw.Fits heap (16*(imageIndex w+w*1024))
  target : work.Fits heap (16*(pitch base w+(4*w)))
  aligned : draw.addr%16 = 0
  apart : draw.slot ≠ work.slot
  pair : ∀ i < w*1024,
    work.initialized (machine base w draw work heap).init 4 (i+(2*pitch base w)) (f.main i).val ∧
    work.initialized (machine base w draw work heap).init 4 (i+(3*pitch base w)) (f.aux i).val

def reads (base w : ℕ) (draw work : Buffer) (l : Loc) := source (pitch base w) work l ∧ draw.outside l

def save (w : ℕ) (draw : Buffer) (t : Id w) := duo draw (imageIndex w+index t)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem args_read (base w : ℕ) (draw work : Buffer) (l : Loc) (a : argsOnly l) : reads base w draw work l := by
  cases l with
  | byte _ idx _ =>
    cases idx
    · exact ⟨trivial,fun _ k => nomatch k⟩
    · exact False.elim a
  | _ => exact False.elim a

theorem paramWork (h : Input base w draw work heap f) (t : Id w) :
    Param (4*w) 1 (kernel base w) [draw.addr,work.addr] heap t argsOnly 524288 work.addr :=
  arg1 (a := work) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
    (n₂ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1") (rest := [array]) t
    (h.target.ptr h.admit (by have := proposal_le base w; omega)) (fun _ _ => trivial) rfl rfl

def loaded (draw : Buffer) (f : Data) (t : Id w) : SymRegs :=
  [(32,u (lo (f.image (index t)))),(31,u draw.addr + wide (u (index t)) 16)] ++
    pins ports t.2.val (keep t.1)

theorem boot (h : Input base w draw work heap f) (t : Id w) (N : Mem) :
    let P := machine base w draw work heap
    ∃ s, Lane P t (reads base w draw work) P.init N (P.env t).start s blank ∧ Abs s 30 (loaded draw f t) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param (4*w) 1 (kernel base w) args heap t (reads base w draw work) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1" 1,array]) t
      (h.proposal.ptr h.admit (by unfold imageIndex; omega)) (fun _ _ => args_read base w _ _ _ trivial) rfl rfl
  have h₁ := (paramWork h t).transport (args_read base w draw work) (fun _ _ => rfl)
  have hb := WorkLayout.index_lt t
  have limit := index_limit h.width t
  have pitchBound := pitch_le base h.width
  have hl : index t < pitch base w := by have := planes_le base w; omega
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := (kernel base w)) (args := args) (heap := heap) t (by have := h.width; omega) (by decide) rfl
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) (kernel base w) t
  have hr (i : ℕ) (hi : i < 4*pitch base w) (l : Loc) (e : work.field 4 i l) :
      reads base w draw work l := ⟨source_main hi _ e,Buffer.disjoint h.apart.symm e⟩
  obtain ⟨a,b⟩ := h.pair _ hb
  have x := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) a
  have y := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) b
  have hm := mad t (by omega : index t < 2^32)
  have hsml : index t < 675840 := by omega
  rw [Digits.Advance.offset hsml,← off_eq,← hm,← toNat_ofNat_lt ((ZMod.val_lt (f.main (index t))).trans (by decide))] at x
  rw [Digits.Advance.offset hsml,← off_eq,← hm,← toNat_ofNat_lt ((ZMod.val_lt (f.aux (index t))).trans (by decide))] at y
  have val := Digits.Advance.signed_eq (ZMod.val_lt (f.main (index t))) (ZMod.val_lt (f.aux (index t)))
  have addr := congrArg (fun j => u draw.addr + wide j 16) hm
  exact straight (P := P) (t := t) (R := reads base w draw work) (M := P.init) (N := N) hs hc hw 30
    [u draw.addr,u work.addr,u (f.main (index t)).val,u (f.aux (index t)).val] (loaded draw f t) rfl
    ⟨h₀,h₁,x,y,congrArg some val,congrArg some addr,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
