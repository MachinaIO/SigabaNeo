import SigabaNeoStd.GPU.PTX.Coop.Atomic
import SigabaNeoStd.GPU.PTX.Block.Shared

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! Generic addresses in the heap range are outside the local and
shared windows. This lets the CUDA compiler mix generic and global
accesses to the ABI arrays, including the cooperative status counter. -/

variable {e : Env Reg Loc} {a w v : ℕ} {m : Mem} {R : Loc → Prop}

def Unified (e : Env Reg Loc) := ∀ al x, ptxHeapBase ≤ x →
  e.locate .generic al x = e.locate (.sp .global) al x

theorem single (e : Env Reg Loc) (sp : Win) (a w : ℕ) :
    e.elems sp w 1 a = (e.bytes sp w w a).map (fun l => [l]) := by
  simp only [Env.elems,Env.bytes,Nat.mul_one,show List.range 1 = [0] by rfl,
    List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.add_zero]
  cases (e.locate sp w a).isSome <;> simp
  cases (List.range w).mapM (fun j => e.locate sp 1 (a+j)) <;> rfl

theorem Unified.elems (h : Unified e) (ha : ptxHeapBase ≤ a) :
    e.elems .generic w 1 a = e.elems (.sp .global) w 1 a := by
  have f : (fun j => e.locate .generic 1 (a+j)) =
      (fun j => e.locate (.sp .global) 1 (a+j)) := funext fun j => h _ _ (by omega)
  rw [single,single,Env.bytes,Env.bytes,h _ _ ha,f]

theorem Unified.load (h : Unified e) (ha : ptxHeapBase ≤ a)
    (read : Load e R m (.sp .global) w a v) : Load e R m .generic w a v := by
  unfold Load
  rw [h.elems ha]
  exact read

theorem unified {d : KDecoded} {ℓ : KLaunch} (shape : ℓ.cluster = (1,1,1)) (c t : ℕ) :
    Unified (ℓ.env d c t) := by
  intro al x hx
  change ℓ.locate d c t .generic al x = ℓ.locate d c t (.sp .global) al x
  rw [KLaunch.locate,KLaunch.locate,Vars.locateIn_generic]
  rw [show ℓ.clusters.shape = (1,1,1) from shape]
  unfold ptxHeapBase at hx
  unfold sharedGeneric localGeneric slotSpace Lachesis.PTX.ctaSharedWindow Lachesis.PTX.vol
  rw [ite_eq_right (by dsimp;omega),ite_eq_right (by omega)]
  rfl

variable {I O : ℕ} {L : PtxHeapLayout I O} {params : List UInt64}
  {ins : Fin I → ByteArray} {sizes : Fin O → ℕ} {sc : ℕ}

structure Heap (e : Env Reg Loc) (m : Mem) (L : PtxHeapLayout I O) (sc : ℕ) : Prop where
  generic : Unified e
  param3 : Load e (ro O) m (.sp .param) 8 1048576 (u L.scratchAddr).toNat
  scratch : ∀ k, 8*k+8 ≤ sc → e.elems (.sp .global) 8 1 (addPtr L.scratchAddr (8*k)).toNat =
    some [(List.range 8).map fun j => .heap 3 (8*k+j)]
  counter : e.bytes .generic 4 4 (u L.statusAddr).toNat = some locations
  zero : Has m 0

theorem heap {d : KDecoded} {name : String} {cfg : PtxLaunchConfig}
    (sig : Signature d name cfg.sharedBytes.toNat)
    (params : List UInt64) (ins : Fin I → ByteArray) (coins : ByteArray)
    (sizes : Fin O → ℕ) (sc : ℕ) (L : PtxHeapLayout I O)
    (ok : AdmissiblePtxLayout params.length (fun i => (ins i).size) (fun _ => 8)
      sizes (fun _ => 8) sc coins.size [] L)
    (scratch : ℕ → Option (Fin 256)) (outs : Fin O → ℕ → Option (Fin 256))
    (adm : (abiLaunch cfg params ins coins sizes sc L scratch outs).Admits d)
    (c t : ℕ) :
    let ℓ := abiLaunch cfg params ins coins sizes sc L scratch outs
    Heap (ℓ.env d c t) (ℓ.init d) L sc := by
  intro ℓ
  have gen := unified (d := d) (ℓ := ℓ) rfl c t
  obtain ⟨_,hs,hsa⟩ := ok.scratch_bounds
  refine ⟨gen,?_,?_,?_,?_⟩
  · have hd := sig.distinct
    simp only [abiV1Vars,List.map_cons,List.map_nil,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
    obtain ⟨⟨_,_,h03,_,_⟩,⟨_,h13,_,_⟩,⟨h23,_,_⟩,_⟩ := hd
    rw [toNat_ofNat_lt (by omega)]
    refine Load.of_map (param (d := d) (ℓ := ℓ) sig c t 3) (fun _ _ => trivial)
      (by norm_num;omega) ?_
    exact fun j _ => prog_init_param3 (d := d) (ℓ := ℓ)
      (n0 := (abiV1Param name 0).name) (n1 := (abiV1Param name 1).name)
      (n2 := (abiV1Param name 2).name) (n3 := (abiV1Param name 3).name)
      (n4 := (abiV1Param name 4).name) (n5 := (abiV1Param name 5).name)
      (a0 := L.paramsAddr) (a1 := L.inViewsDescAddr) (a2 := L.outViewsDescAddr)
      (a3 := L.scratchAddr) (a4 := L.coinsAddr) (a5 := L.statusAddr)
      (by rw [sig.params];rfl) rfl h03 h13 h23 j
  · intro k hk
    have h3 : ℓ.allocs[3]? = some ⟨L.scratchAddr,sc,_⟩ := rfl
    rw [addPtr,← UInt64.ofNat_add,toNat_ofNat_lt (by omega)]
    exact global (d := d) (ℓ := ℓ) sig adm c t h3 (by decide) (by dsimp;omega) hk
  · have v := (view (cfg := cfg) sig params ins coins sizes sc L ok scratch outs adm c t).status
    have ha : ptxHeapBase ≤ (u L.statusAddr).toNat := by
      obtain ⟨h,hi,_⟩ := ok.status_bounds
      rw [toNat_ofNat_lt (by omega)]
      exact h
    change (ℓ.env d c t).elems (.sp .global) 4 1 (u L.statusAddr).toNat = _ at v
    rw [← gen.elems ha,single] at v
    obtain ⟨xs,hx,he⟩ := Option.map_eq_some_iff.mp v
    rw [hx]
    simpa [locations] using congrArg (fun z => z.head?) he
  · obtain ⟨_,_,_,_,⟨_,_,_,_,init⟩,_⟩ :=
      abiLaunch_alloc_fixed (d := d) params ins coins sizes sc L scratch outs
    intro j hj
    simp only [bits,Nat.zero_div,Nat.zero_mod]
    exact init j hj

end PtxSym.Block.Coop
