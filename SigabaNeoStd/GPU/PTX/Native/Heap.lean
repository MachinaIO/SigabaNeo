import SigabaNeoStd.GPU.PTX.Native.Launch

namespace PtxSym.Native
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! Global and generic addressing of disjoint native input and output arrays. -/

structure Heap (e : Env Reg Loc) (m : Mem) (L : Layout) (ins : Inputs) (sz : Sizes) : Prop where
  unified : Coop.Unified e
  ok : OK ins sz L
  read : ∀ (i : Fin 2) (w o : ℕ), (w = 4 ∨ w = 8) → o % w = 0 → o+w ≤ (ins i).size →
    ∀ v : ℕ, v < 2^(8*w) →
    (∀ j < w, ((ins i).data.getD (o+j) 0).toNat = bits v (8*j) 8) →
    Load e (ro 1) m (.sp .global) w (addPtr (L.inAddrs i) o).toNat v
  write : ∀ (w o : ℕ), (w = 4 ∨ w = 8) → o % w = 0 → o+w ≤ sz 0 →
    e.elems .generic w 1 (addPtr (L.outAddrs 0) o).toNat =
      some [(List.range w).map fun b => .heap 6 (o+b)]

variable {x y z b : UInt32} {ins : Inputs} {sz : Sizes} {L : Layout} {B : Binding 2 1}
  {d : KDecoded} {s : Scratch} {outs : Outputs} {c t : ℕ} {e : Env Reg Loc} {m : Mem}

theorem add_val {a b : ℕ} (h : a+b < 2^64) : (addPtr a b).toNat = a+b := by
  rw [addPtr,← UInt64.ofNat_add,toNat_ofNat_lt h]

theorem heap (sig : Plain d) (ok : OK ins sz L)
    (adm : (make B x y z b ins sz L s outs).Admits d) (c t : ℕ) :
    let ℓ := make B x y z b ins sz L s outs
    Heap (ℓ.env d c t) (ℓ.init d) L ins sz := by
  intro ℓ
  let out := if B.clear then (fun _ _ => some 0 : Outputs) else outs
  have addr {w o k : ℕ} {A : Alloc} (ha : ℓ.allocs[k]? = some A)
      (hw : 0 < w) (hb : (A.base+o) % w = 0) (hi : o+w ≤ A.size) :=
    globalOfNoGlobals (d := d) (ℓ := ℓ) sig.globals adm c t ha hw hb hi
  have unify := Coop.unified (d := d) (ℓ := ℓ) rfl c t
  refine ⟨unify,ok,?_,?_⟩
  · intro i w o hw ho hb v hv val
    obtain ⟨A,hA,base,sz',bytes⟩ := abiLaunch_alloc_in (d := d) [] ins ByteArray.empty sz
      (fun _ => 8) (fun _ => 8) 0 L ok s out i
    obtain ⟨_,bound,align⟩ := ok.in_bounds i
    rw [add_val (by omega),← base]
    refine Load.of_map (addr hA (by omega) (by rcases hw with rfl|rfl <;> omega) (by omega))
      (fun _ _ => ?_) hv ?_
    · simp [Block.ro,isWritableAllocIdx];omega
    · intro j hj
      have hj' : o+j < (ins i).data.size := by change o+j < (ins i).size;omega
      refine (bytes _ hj').trans (congrArg Val.num ?_)
      have eq := val j hj
      unfold Array.getD at eq
      rw [dite_eq_left hj'] at eq
      exact eq
  · intro w o hw ho hb
    obtain ⟨A,hA,base,sz'⟩ := (abiLaunch_alloc_fixed (d := d) []
      ins ByteArray.empty sz 0 L s out).2.2.2.2.2 0
    obtain ⟨lo,bound,align⟩ := ok.out_bounds 0
    rw [add_val (by omega),unify.elems (by omega),← base]
    exact addr hA (by omega) (by rcases hw with rfl|rfl <;> omega) (by omega)

theorem Heap.load (h : Heap e m L ins sz) (i : Fin 2) (w o : ℕ)
    (hw : w = 4 ∨ w = 8) (ho : o % w = 0) (hb : o+w ≤ (ins i).size)
    (v : ℕ) (hv : v < 2^(8*w))
    (value : ∀ j < w, ((ins i).data.getD (o+j) 0).toNat = bits v (8*j) 8) :
    Load e (ro 1) m .generic w (addPtr (L.inAddrs i) o).toNat v := by
  refine h.unified.load ?_ (h.read i w o hw ho hb v hv value)
  obtain ⟨lo,bound,_⟩ := h.ok.in_bounds i
  rw [add_val (by omega)]
  omega

theorem Heap.store (h : Heap e m L ins sz) (o w : ℕ)
    (hw : w = 4 ∨ w = 8) (ho : o % w = 0) (hi : o+w ≤ sz 0)
    (output : ByteArray) (x : ℕ) (value : ∀ j < w, (output.data.getD (o+j) 0).toNat =
      bits (x % 2^(8*w)) (8*j) 8) :
    Store e (results m 0 (fun _ : Fin 1 => output)) .generic w (addPtr (L.outAddrs 0) o).toNat x
      (bytes 6 o w) := by
  apply Store.of_map (h.write _ _ hw ho hi)
  · intro a b e
    simpa using e
  · exact fun _ => Iff.rfl
  · intro j hj
    exact congrArg Val.num (value j hj)

end PtxSym.Native
