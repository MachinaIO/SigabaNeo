import SigabaNeoStd.Lattices.GPU.Runtime.Ports

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-! Extra ABI facts for the CRT kernels. The input arrays can use either
word width. A generic pointer into a heap allocation is a global address
because all legal heap addresses lie above both per-CTA windows. -/

variable {a : ℕ} {p : Invocation a} {L : PtxHeapLayout a 1} {e : Env Reg Loc}
  {M N : Mem} {R W : Loc → Prop} {sp : Win} {w i j n x : ℕ}

abbrev LayoutOK (p : Invocation a) (L : PtxHeapLayout a 1) :=
  AdmissiblePtxLayout p.params.length (fun i => (p.inputs i).encode.size)
    (fun _ => 8) p.call.outputBytes (fun _ => 8) p.scratch p.tape.encode.size [] L

def Unified (e : Env Reg Loc) :=
  ∀ n, ptxHeapBase ≤ n → ∀ w, e.elems .generic w 1 n = e.elems (.sp .global) w 1 n

theorem unified {ℓ : KLaunch} {d : KDecoded} (h : ℓ.clusters.shape = (1,1,1))
    (c t : ℕ) : Unified (ℓ.env d c t) := by
  have eq (al m : ℕ) (b : ptxHeapBase ≤ m) :
      (ℓ.env d c t).locate .generic al m = (ℓ.env d c t).locate (.sp .global) al m := by
    change ℓ.locate d c t .generic al m = ℓ.locate d c t (.sp .global) al m
    unfold KLaunch.locate
    rw [Vars.locateIn_generic, h]
    change (match if sharedGeneric ≤ m ∧ m-sharedGeneric < 1*Lachesis.PTX.ctaSharedWindow then _
      else if localGeneric ≤ m ∧ m-localGeneric < slotSpace then _ else _ with
      | some l => some l | none => ℓ.allocLoc al m) = _
    unfold ptxHeapBase at b
    unfold sharedGeneric localGeneric slotSpace Lachesis.PTX.ctaSharedWindow
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  intro n b w
  have e1 (i : ℕ) :
      (fun j => (ℓ.env d c t).locate .generic 1 (n+i*w+j)) =
      fun j => (ℓ.env d c t).locate (.sp .global) 1 (n+i*w+j) :=
    funext fun j => eq 1 _ (by omega)
  simp only [Env.elems,eq _ n b,e1]

structure Arena (p : Invocation a) (L : PtxHeapLayout a 1) (e : Env Reg Loc) (M : Mem) : Prop where
  ok : LayoutOK p L
  view : View e M L p.params p.call.inputs p.call.outputBytes
  unified : Unified e
  scratchPtr : Load e (ro 1) M (.sp .param) 8 1048576 L.scratchAddr
  tapePtr : Load e (ro 1) M (.sp .param) 8 1310720 L.coinsAddr
  tape : ∀ i, p.tape.width = 8 → i < p.tape.count →
    Load e (ro 1) M (.sp .global) 8 (L.coinsAddr+8*i) (p.tape.get i)
  scratch : ∀ o, o%8 = 0 → o+8 ≤ p.scratch →
    e.elems (.sp .global) 8 1 (L.scratchAddr+o) =
      some [(List.range 8).map fun j => .heap 3 (o+j)]
  zero : ∀ j < 4, M (.heap 5 j) = .num 0

theorem arena {cfg : PtxLaunchConfig} {d : KDecoded} {name : String}
    (sig : Signature d name cfg.sharedBytes.toNat) (ok : LayoutOK p L)
    (scratch : ℕ → Option (Fin 256)) (outs : Fin 1 → ℕ → Option (Fin 256))
    (adm : (abiLaunch cfg p.params p.call.inputs p.tape.encode p.call.outputBytes p.scratch L scratch outs).Admits d)
    (c t : ℕ) :
    let ℓ := abiLaunch cfg p.params p.call.inputs p.tape.encode p.call.outputBytes p.scratch L scratch outs
    Arena p L (ℓ.env d c t) (ℓ.init d) := by
  intro ℓ
  obtain ⟨_,_,_,⟨A,hA,ba,sz,coins⟩,⟨_,_,_,_,z⟩,_⟩ :=
    abiLaunch_alloc_fixed (d := d) p.params p.call.inputs p.tape.encode p.call.outputBytes
      p.scratch L scratch outs
  have hd := sig.distinct
  simp only [abiV1Vars,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at hd
  obtain ⟨⟨h01,h02,h03,h04,h05⟩,⟨h12,h13,h14,h15⟩,⟨h23,h24,h25⟩,⟨h34,h35⟩,h45,_⟩ := hd
  obtain ⟨_,_,_,a4,_⟩ := prog_init_params_six (d := d) (ℓ := ℓ)
    (n0 := (abiV1Param name 0).name) (n1 := (abiV1Param name 1).name)
    (n2 := (abiV1Param name 2).name) (n3 := (abiV1Param name 3).name)
    (n4 := (abiV1Param name 4).name) (n5 := (abiV1Param name 5).name)
    (a0 := L.paramsAddr) (a1 := L.inViewsDescAddr) (a2 := L.outViewsDescAddr)
    (a3 := L.scratchAddr) (a4 := L.coinsAddr) (a5 := L.statusAddr)
    (by rw [sig.params];rfl) rfl h01 h02 h12 h05 h15 h25 h35 h45 h04 h14 h24 h34
  have a3 := prog_init_param3 (d := d) (ℓ := ℓ)
    (n0 := (abiV1Param name 0).name) (n1 := (abiV1Param name 1).name)
    (n2 := (abiV1Param name 2).name) (n3 := (abiV1Param name 3).name)
    (n4 := (abiV1Param name 4).name) (n5 := (abiV1Param name 5).name)
    (a0 := L.paramsAddr) (a1 := L.inViewsDescAddr) (a2 := L.outViewsDescAddr)
    (a3 := L.scratchAddr) (a4 := L.coinsAddr) (a5 := L.statusAddr)
    (by rw [sig.params];rfl) rfl h03 h13 h23
  obtain ⟨_,hc,ac⟩ := ok.coins_bounds
  obtain ⟨_,hs,ass⟩ := ok.scratch_bounds
  have get := param (d := d) (ℓ := ℓ) sig c t
  refine ⟨ok,Block.view (cfg := cfg) sig _ _ _ _ _ _ ok scratch outs adm c t,unified rfl c t,
    Load.of_map (get 3) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a3 j),
    Load.of_map (get 4) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a4 j),?_,?_,z⟩
  · intro i width hi
    have lim : 8*i+8 ≤ p.tape.encode.size := by
      rw [Buffer.size_encode,Buffer.size,width]; omega
    rw [← ba]
    refine Load.of_map (global (d := d) (ℓ := ℓ) sig adm c t hA (by decide) (by omega)
      (by omega)) (fun _ _ => rfl) ?_ ?_
    · simpa only [width] using p.tape.fits i
    · intro j hj
      have h : 8*i+j < p.tape.encode.data.size := by change _ < p.tape.encode.size;omega
      have b := Buffer.byte (v:=p.tape) hi (show j < p.tape.width by omega)
      rw [width,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some] at b
      exact (coins _ h).trans (congrArg Val.num b)
  · intro o al bd
    let S : Alloc := ⟨L.scratchAddr,p.scratch,scratch⟩
    have hS : ℓ.allocs[3]? = some S := by rfl
    exact global (d := d) (ℓ := ℓ) (o:=o) sig adm c t hS (by decide)
      (by change (L.scratchAddr+o)%8 = 0;omega) bd

end SigabaNeo.Lattices.GPU.Runtime
