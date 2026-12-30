import SigabaNeoStd.GPU.Native
import SigabaNeoStd.GPU.PTX.Native.Arguments
import SigabaNeoStd.GPU.PTX.Coop.Memory

namespace PtxSym.Native
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! The original kernel parameters replace the six device addresses.
Allocation sizes, separation and little-endian access are independent
of that choice. Both legacy calls use two input buffers and one output. -/

abbrev Layout := PtxHeapLayout 2 1
abbrev Inputs := Fin 2 → ByteArray
abbrev Sizes := Fin 1 → ℕ
abbrev Scratch := ℕ → Option (Fin 256)
abbrev Outputs := Fin 1 → Scratch

def config (x y z b : UInt32) : PtxLaunchConfig := ⟨x,y,z,b,1,1,0,false⟩

def call (x y z b : UInt32) (ins : Inputs) (sz : Sizes) : Call 2 :=
  ⟨config x y z b,[],ins,sz,0⟩

abbrev OK (ins : Inputs) (sz : Sizes) (L : Layout) :=
  AdmissiblePtxLayout 0 (fun i => (ins i).size) (fun _ => 8) sz (fun _ => 8) 0 0 [] L

structure Shape (x y z b : UInt32) : Prop where
  gx : 0 < x.toNat
  gy : 0 < y.toNat
  gz : 0 < z.toNat
  bx : 0 < b.toNat
  hx : x.toNat < 2^31
  hy : y.toNat ≤ 65535
  hz : z.toNat ≤ 65535
  hb : b.toNat ≤ 1024

structure Plain (d : KDecoded) : Prop where
  globals : (d.vars 0).vars.filter (·.space == .global) = []
  dirs : d.dirs = []
  peers : d.peers = false

variable {x y z b : UInt32} {ins : Inputs} {sz : Sizes} {L : Layout} {B : Binding 2 1}
  {d : KDecoded} {s : Scratch} {outs : Outputs} {t c : ℕ}

abbrev make (B : Binding 2 1) (x y z b : UInt32) (ins : Inputs) (sz : Sizes)
    (L : Layout) (s : Scratch) (outs : Outputs) :=
  B.launch (call x y z b ins sz) ByteArray.empty L s outs

theorem admits (sig : Plain d) (dim : Shape x y z b) (ok : OK ins sz L)
    (hlen : (B.args L).length = d.params.length)
    (hargs : ∀ p n, (p,n) ∈ d.params.zip (B.args L) → n < 256^p.size) :
    (make B x y z b ins sz L s outs).Admits d := by
  let core := {d with V := abiV1Vars "", ext := none}
  have hp : core.params.length = 6 ∧ ∀ v ∈ core.params, v.size = 8 := by
    change (abiV1Vars "").vars.length = 6 ∧ ∀ v ∈ (abiV1Vars "").vars, v.size = 8
    decide
  have hv : ∀ v ∈ core.V.vars, v.space = .param := by
    simp [core,abiV1Vars,abiV1Param]
  let out := if B.clear then (fun _ _ => some 0 : Outputs) else outs
  obtain ⟨_,_,_,_,hb,hd,_,_,_,_,_⟩ := abiLaunch_admits core hp hv rfl sig.dirs sig.peers
    [] ins ByteArray.empty sz (fun _ => 8) (fun _ => 8) 0 L ok s out
  refine ⟨⟨dim.hx,dim.hy,dim.hz⟩,⟨dim.hb,by change 1 ≤ 1024;decide,by change 1 ≤ 64;decide⟩,hlen,hargs,hb,hd,?_,.nil,
    by simp [make,Binding.launch,abiLaunch],?_,?_⟩
  · intro A hA c t n hlo hhi
    have large := heap_large (cfg := config x y z b) (params := []) (ins := ins)
      (coins := ByteArray.empty) (scratch := s) (outs := out) ok hA hlo hhi
    rw [Vars.locateIn_generic]
    change (if sharedGeneric ≤ n ∧ n-sharedGeneric < 1*Lachesis.PTX.ctaSharedWindow then _
      else if localGeneric ≤ n ∧ n-localGeneric < slotSpace then _ else _) = _
    unfold ptxHeapBase at large
    unfold sharedGeneric localGeneric slotSpace Lachesis.PTX.ctaSharedWindow
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    change (d.vars 0).locate c t .global 1 n = none
    unfold Vars.locate
    rw [sig.globals]
    rfl
  · rw [sig.dirs]
    change (Lachesis.PTX.checkLaunchDirectives []
      ⟨(x.toNat,y.toNat,z.toNat),(b.toNat,1,1),some (1,1,1)⟩).toOption = some (1,1,1)
    simp [Lachesis.PTX.checkLaunchDirectives,dim.gx.ne',dim.gy.ne',dim.gz.ne',dim.bx.ne',
      Lachesis.PTX.vol]
    rw [Nat.mod_one,Nat.mod_one,Nat.mod_one]
    rfl
  · rw [sig.peers]
    rfl

theorem zero (j : ℕ) (hj : j < 4) :
    (make B x y z b ins sz L s outs).init d (.heap 5 j) = .num 0 :=
  (abiLaunch_alloc_fixed (d := d) [] ins ByteArray.empty sz 0 L s
    (if B.clear then fun _ _ => some 0 else outs)).2.2.2.2.1.elim
    (fun _ h => h.2.2.2 j hj)

theorem cleared (ok : OK ins sz L) (clear : B.clear = true) (j : ℕ) :
    (make B x y z b ins sz L s outs).init d (.heap 6 j) = .num 0 := by
  have no (i : Fin 2) : ¬(L.inAddrs i == L.outAddrs 0 &&
      (ins i).size == sz 0 && sz 0 > 0) := by
    have h := (ok.in_out_alias i 0).resolve_right (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    unfold DisjointRange at h
    rcases h with h|h <;> omega
  simp only [KLaunch.init,Loc.init,make,Binding.launch,call,abiLaunch,
    List.nil_append,List.cons_append,List.getElem?_cons_succ,List.ofFn_succ,List.getElem?_cons_zero,
    Option.bind_some,clear,↓reduceIte]
  have h : ((List.finRange 2).find? fun i => L.inAddrs i == L.outAddrs 0 &&
        (ins i).size == sz 0 && sz 0 > 0) = none := List.find?_eq_none.mpr (fun i _ => no i)
  erw [h]
  rfl

end PtxSym.Native
