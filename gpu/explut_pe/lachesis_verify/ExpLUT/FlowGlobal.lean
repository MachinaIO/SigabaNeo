import ExpLUT.FlowOutside

/-! Any checked grid preserves previously published addresses and all unowned bytes. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {a : Nat} {h : Heap} {m n : Bytes}

/-- The heap address must resolve at a published byte. This holds with
a sparse overlay, even if different cells are in different allocations. -/
theorem represented (b : Batch) (hit : (snapshot h m a).isSome) :
    (location h a).isSome ∧ available (b.init h) m (cell h a) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  have point : ∀ j < 1, snapshot h m (a+j) = some (byteOf v.val j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    have low : byteOf v.val 0 = v := by
      apply Fin.ext
      simp [byteOf,bits]
    simpa [low] using hv
  obtain ⟨cov,read⟩ := replay_read_span b (k := 1) v.isLt point
  refine ⟨cov 0 (by decide),v.val,?_⟩
  change readLE _ m [cell h a] = some v.val at read
  simpa [readLE] using read

theorem checked_preserves {b : Batch} {out : List PEArray} {c : Nat} {is : List Nat}
    (exec : Checked.serial b h (fun i => Dense.checkEvent h b.dim i
      (fun k j => Dense.ownsByte out c i (absAddr h k j))
      (fun k j => Dense.readsByte out c i (absAddr h k j))) is m = some n) :
    (∃ u, Preserves m u ∧ n = heapOnly u) ∧
    (∀ x, (∀ i < c, ¬ Dense.ownsByte out c i x) →
      stored h n x = stored h m x ∧ snapshot h n x = snapshot h m x) := by
  induction is generalizing m with
  | nil =>
    cases exec
    exact ⟨⟨m,Preserves.same _,rfl⟩,fun x _ =>
      ⟨congrFun (replay_wait h m).2.1 x,congrFun (replay_wait h m).2.2 x⟩⟩
  | cons i is ih =>
    rw [Checked.serial] at exec
    split at exec
    · dsimp only at exec
      split at exec
      · contradiction
      next r he =>
        obtain ⟨⟨u,step,rfl⟩,outside⟩ := ih exec
        refine ⟨⟨_,(preserves_drive he).thenDo step,rfl⟩,?_⟩
        intro x ban
        have unmodified : stored h r.bytes x = stored h m x ∧
            snapshot h r.bytes x = snapshot h m x := by
          apply outside_stored
          intro p j address
          refine outside_drive ?_ he
          rw [address]
          by_cases hi : i < c
          · exact Bool.eq_false_iff.mpr (ban i hi)
          · simp [Dense.ownsByte,hi]
        exact ⟨(outside x ban).1.trans unmodified.1,(outside x ban).2.trans unmodified.2⟩
    · contradiction

theorem checked_global {b : Batch} {out : List PEArray} {c : Nat}
    (exec : Checked.grid b h out c m = some n) :
    Fresh n ∧ (∀ x, (snapshot h m x).isSome → (snapshot h n x).isSome) ∧
      (∀ x, (∀ i < c, ¬ Dense.ownsByte out c i x) →
        stored h n x = stored h m x ∧ snapshot h n x = snapshot h m x) := by
  obtain ⟨⟨u,grow,rfl⟩,outer⟩ := checked_preserves exec
  refine ⟨(replay_wait h u).1,?_,outer⟩
  intro x hx
  rw [(replay_wait h u).2.2]
  obtain ⟨loc,src⟩ := represented b hx
  obtain ⟨l,he⟩ := Option.isSome_iff_exists.mp loc
  obtain ⟨p,j,alloc,rfl,_,_,_⟩ := replay_location he
  obtain ⟨v,hv⟩ := grow.keeps _ _ src
  simp only [cell,he,Option.getD_some] at hv
  simp only [snapshot,stored,he,Option.bind_eq_bind,Option.bind_some]
  change (match u[Loc.heap p j]? with
    | some z => some z.val
    | none => match (match h[p]?.bind (·.init j) with
                    | some z => Val.num z.val
                    | none => Val.leftover) with
               | .num t => if t < 256 then some t else none
               | _ => none) = some v at hv
  cases h₁ : u[Loc.heap p j]? <;> cases h₂ : h[p]?.bind (·.init j) <;> simp [h₁,h₂] at hv ⊢

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.represented
#print axioms Flow.checked_preserves
#print axioms Flow.checked_global
end ExpLUT
