import ExpLUT.ReplayGraph

/-! Sufficient launch-admission conditions for dense and stream replays.
Use disjoint simulated allocations outside the generic local window. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay

def Replay.heapOK (heap : List Alloc) :=
  heap.all (fun a => decide (localGeneric + slotSpace ≤ a.base ∧ a.base+a.size ≤ B)) &&
    decide (∀ i j : Fin heap.length, i ≠ j →
      heap[i].base+heap[i].size ≤ heap[j].base ∨ heap[j].base+heap[j].size ≤ heap[i].base)

/-- Kernels with declared global variables require their own
address-separation check. The audited entries need only local and param. -/
def Replay.Batch.accepted (b : Batch) (heap : List Alloc) :=
  let l := b.launch heap
  let d := b.kernel
  decide (b.grid < 2^31 ∧ b.dim ≤ 1024) &&
  b.args.length == d.params.length &&
  (d.params.zip b.args).all (fun (v,x) => x < 256^v.size) &&
  heapOK heap &&
  ((d.vars 0).vars.filter (·.space == .global)).isEmpty &&
  (PTX.checkLaunchDirectives d.dirs { grid := l.grid, block := l.block, cluster := some l.cluster }).toOption ==
    some l.cluster &&
  (checkCluster d.peers l.cluster).isOk

theorem replay_admits {b : Batch} {heap : List Alloc} (ok : b.accepted heap = true) :
    (b.launch heap).Admits b.kernel := by
  simp only [Batch.accepted,heapOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨grid,dim⟩,args⟩,fit⟩,room,separate⟩,globals⟩,dirs⟩,peers⟩ := ok
  have space (a : Alloc) (ha : a ∈ heap) :
      localGeneric+slotSpace ≤ a.base ∧ a.base+a.size ≤ B :=
    of_decide_eq_true (List.all_eq_true.mp room a ha)
  refine ⟨⟨grid,by simp [Batch.launch],by simp [Batch.launch]⟩,⟨dim,by simp [Batch.launch],by simp [Batch.launch]⟩,args,?_,?_,?_,?_,.nil,?_,dirs,peers⟩
  · intro v x h
    exact of_decide_eq_true (List.all_eq_true.mp fit (v,x) h)
  · intro a ha
    exact (space a ha).2
  · intro i j a c hi hj ne
    obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact separate ⟨i,li⟩ ⟨j,lj⟩ (fun eq => ne (congrArg Fin.val eq))
  · intro a ha c t n lo _
    have bound := (space a ha).1
    rw [Vars.locateIn_generic]
    have outside : ¬(localGeneric ≤ n ∧ n-localGeneric < slotSpace) := by omega
    rw [ite_eq_right (show ¬(sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol (b.launch heap).clusters.shape * PTX.ctaSharedWindow) from by
      change ¬(2^40 ≤ n ∧ n - 2^40 < 1*2^24)
      unfold localGeneric slotSpace at bound
      omega),ite_eq_right outside]
    simp [Vars.locate,globals,show (b.launch heap).dyn = 0 from rfl]
  · intro _ h
    exact False.elim (List.not_mem_nil h)

#print axioms replay_admits
end ExpLUT
