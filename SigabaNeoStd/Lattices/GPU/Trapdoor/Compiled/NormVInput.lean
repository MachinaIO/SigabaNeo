import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.StoreVector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceInput

/-!
# Inputs of norm_v_kernel and the two-prime lift of each coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 355000

open Recovery

abbrev Id := Threads 124 1
abbrev Group := Fin (124*1*1)

def launch (draw work : Buffer) (heap : List Alloc) := grid 124 1 [draw.addr,work.addr] heap
abbrev machine (draw work : Buffer) (heap : List Alloc) := (launch draw work heap).prog norm_v_kernel

structure Data where
  main : ℕ → ZMod 2013265921
  aux : ℕ → ZMod 1811939329

def Data.image (f : Data) (i : ℕ) := recover (f.main i).val (f.aux i).val

def Data.terms (f : Data) : Terms := fun c j =>
  let x := f.image (c%124*256+j)
  x*x

def keep (c : Group) : SymRegs := [(1,u (c.val%124))]

structure Input (draw work : Buffer) (heap : List Alloc) (f : Data) : Prop where
  admit : (launch draw work heap).Admits norm_v_kernel
  proposal : draw.Fits heap (16*(85760+31744))
  target : work.Fits heap (16*(349184+124))
  aligned : draw.addr%16 = 0
  apart : draw.slot ≠ work.slot
  pair : ∀ i < 31744,
    work.initialized (machine draw work heap).init 4 (i+698368) (f.main i).val ∧
    work.initialized (machine draw work heap).init 4 (i+1047552) (f.aux i).val

def reads (draw work : Buffer) (l : Loc) := source work l ∧ draw.outside l

def save (draw : Buffer) (t : Id) := duo draw (85760+index t)

variable {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem args_read (draw work : Buffer) (l : Loc) (a : argsOnly l) : reads draw work l := by
  cases l with
  | byte _ idx _ =>
    cases idx
    · exact ⟨trivial,fun _ k => nomatch k⟩
    · exact False.elim a
  | _ => exact False.elim a

theorem paramWork (h : Input draw work heap f) (t : Id) :
    Param 124 1 norm_v_kernel [draw.addr,work.addr] heap t argsOnly 524288 work.addr :=
  arg1 (a := work) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
    (n₂ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1") (rest := [array]) t
    (h.target.ptr h.admit (by decide)) (fun _ _ => trivial) rfl rfl

def loaded (draw : Buffer) (f : Data) (t : Id) : SymRegs :=
  [(32,u (lo (f.image (index t)))),(31,u draw.addr + wide (u (index t)) 16)] ++
    pins ports t.2.val (keep t.1)

theorem boot (h : Input draw work heap f) (t : Id) (N : Mem) :
    let P := machine draw work heap
    ∃ s, Lane P t (reads draw work) P.init N (P.env t).start s blank ∧ Abs s 30 (loaded draw f t) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param 124 1 norm_v_kernel args heap t (reads draw work) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1" 1,array]) t
      (h.proposal.ptr h.admit (by decide)) (fun _ _ => args_read _ _ _ trivial) rfl rfl
  have h₁ := (paramWork h t).transport (args_read draw work) (fun _ _ => rfl)
  have hb : index t < 31744 := index_bound (by decide) t
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := norm_v_kernel) (args := args) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = norm_v_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) norm_v_kernel t
  have hr (i : ℕ) (hi : i < 1396736) (l : Loc) (e : work.field 4 i l) :
      reads draw work l := ⟨source_main hi _ e,Buffer.disjoint h.apart.symm e⟩
  obtain ⟨a,b⟩ := h.pair _ hb
  have x := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) a
  have y := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) b
  have hm := mad t (by omega : index t < 2^32)
  have hl : index t < 349184 := by omega
  rw [Digits.Advance.offset hl,← hm,← toNat_ofNat_lt ((ZMod.val_lt (f.main (index t))).trans (by decide))] at x
  rw [Digits.Advance.offset hl,← hm,← toNat_ofNat_lt ((ZMod.val_lt (f.aux (index t))).trans (by decide))] at y
  have val := Digits.Advance.signed_eq (ZMod.val_lt (f.main (index t))) (ZMod.val_lt (f.aux (index t)))
  have addr := congrArg (fun j => u draw.addr + wide j 16) hm
  exact straight (P := P) (t := t) (R := reads draw work) (M := P.init) (N := N) hs hc hw 30
    [u draw.addr,u work.addr,u (f.main (index t)).val,u (f.aux (index t)).val] (loaded draw f t) rfl
    ⟨h₀,h₁,x,y,congrArg some val,congrArg some addr,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
