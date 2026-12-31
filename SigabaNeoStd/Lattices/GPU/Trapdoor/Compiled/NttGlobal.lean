import SigabaNeoStd.GPU.PTX.Coop.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDevice

/-!
# Heap buffers of the NTT launch

The NTT kernels read their tables through native global loads and their
matrix through generic addresses. Both resolve to the same allocation bytes,
because the launch has one block per cluster and the buffer lies in the heap
range.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

namespace Buffer

variable {p : Buffer} {M : Mem} {i v : ℕ}

/-- The low and the high word of a little-endian 64-bit cell. -/
theorem initialized.halves (h : p.initialized M 8 i v) :
    p.initialized M 4 (2*i) (v % 2^32) ∧ p.initialized M 4 (2*i+1) (v / 2^32) := by
  obtain ⟨hv,hm⟩ := h
  have hv' : v < 2^64 := hv
  refine ⟨⟨Nat.mod_lt _ (by norm_num),fun j hj => ?_⟩,
    ⟨by change v/2^32 < 2^32; omega,fun j hj => ?_⟩⟩
  · rw [show p.offset+4*(2*i)+j = p.offset+8*i+j by omega,hm j (by omega)]
    refine congrArg Val.num ?_
    unfold bits
    interval_cases j <;> norm_num <;> omega
  · rw [show p.offset+4*(2*i+1)+j = p.offset+8*i+(4+j) by omega,hm (4+j) (by omega)]
    refine congrArg Val.num ?_
    unfold bits
    interval_cases j <;> norm_num <;> omega

theorem initialized.low (h : p.initialized M 8 i v) : p.initialized M 4 (2*i) (v % 2^32) :=
  h.halves.1

theorem initialized.high (h : p.initialized M 8 i v) : p.initialized M 4 (2*i+1) (v / 2^32) :=
  h.halves.2

end Buffer

namespace Ntt

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Buffer} {polys count packed n w i v : ℕ} {heap : List Alloc} {f : Bool}
  {R : WriteSet}

theorem no_globals (f : Bool) :
    ((kernel f).vars 8192).vars.filter (·.space == .global) = [] := by
  cases f <;> rfl

theorem unified (t : Id polys count) :
    Coop.Unified (((launch polys count packed heap).prog (kernel f)).env t) :=
  Coop.unified (ℓ := launch polys count packed heap) (d := kernel f) rfl t.1.val t.2.val

theorem address_eq (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f)) (hi : w*i+w ≤ n) (hw : 0 < w) :
    (addPtr p.addr (w*i)).toNat = p.addr+w*i := by
  obtain ⟨_,a,h,e,h'⟩ := hp
  have hmax := ha.2.2.2.2.1 a (List.mem_of_getElem? h)
  exact Native.add_val (by omega)

theorem address (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f))
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Id polys count) :
    (((launch polys count packed heap).prog (kernel f)).env t).elems (.sp .global) w 1
        (addPtr p.addr (w*i)).toNat =
      some [(List.range w).map fun j => .heap p.slot (p.offset+w*i+j)] := by
  rw [address_eq hp ha hi (by omega)]
  obtain ⟨hal,a,h,e,h'⟩ := hp
  have al : (a.base+(p.offset+w*i)) % w = 0 := by
    rw [← Nat.add_assoc,e,Nat.add_mul_mod_self_left]
    rcases hw with rfl|rfl <;> omega
  rw [← e,Nat.add_assoc]
  exact globalOfNoGlobals (ℓ := launch polys count packed heap) (no_globals f) ha _ _ h
    (by omega) al (by omega)

theorem generic (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f)) (hb : ptxHeapBase ≤ p.addr)
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Id polys count) :
    (((launch polys count packed heap).prog (kernel f)).env t).elems .generic w 1
        (addPtr p.addr (w*i)).toNat =
      some [(List.range w).map fun j => .heap p.slot (p.offset+w*i+j)] := by
  rw [(unified t).elems (by rw [address_eq hp ha hi (by omega)]; omega)]
  exact address hp ha hw hi t

/-- Native global load, eight bytes for a power and four for a high Shoup word. -/
theorem load (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f))
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Id polys count)
    (hr : ∀ l, p.field w i l → R l)
    (hv : p.initialized ((launch polys count packed heap).init (kernel f)) w i v) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .global)
      w (addPtr p.addr (w*i)).toNat v :=
  Load.of_map (address hp ha hw hi t) (fun j hj => hr _ ⟨j,hj,rfl⟩) hv.1 hv.2

/-- Generic load of one matrix word. -/
theorem genericLoad (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f)) (hb : ptxHeapBase ≤ p.addr)
    (hi : 4*i+4 ≤ n) (t : Id polys count) (hr : ∀ l, p.field 4 i l → R l)
    (hv : p.initialized ((launch polys count packed heap).init (kernel f)) 4 i v) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) .generic
      4 (addPtr p.addr (4*i)).toNat v :=
  (unified t).load (by rw [address_eq hp ha hi (by omega)]; omega) (load hp ha (.inl rfl) hi t hr hv)

/-- Generic store of one matrix word. -/
theorem genericStore {N : Mem} (hp : p.Fits heap n)
    (ha : (launch polys count packed heap).Admits (kernel f)) (hb : ptxHeapBase ≤ p.addr)
    (hi : 4*i+4 ≤ n) (t : Id polys count) (hv : p.initialized N 4 i v) :
    Store (((launch polys count packed heap).prog (kernel f)).env t) N .generic
      4 (addPtr p.addr (4*i)).toNat v (p.field 4 i) := by
  refine Store.of_map (generic hp ha hb (.inl rfl) hi t) ?_ (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · rw [Nat.mod_eq_of_lt hv.1]
    exact hv.2

end Ntt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
