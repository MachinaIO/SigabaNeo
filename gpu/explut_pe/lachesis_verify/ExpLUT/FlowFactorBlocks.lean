import ExpLUT.FlowFactorABI

/-! Resolve concrete vector locations to global allocation cells or a lane's private depot. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

theorem heap_blocks {h : Heap} {e : E}
    (map : ∀ al x, e.locate (.sp .global) al x = if x % al = 0 then location h x else none)
    (ok : CoveredBytes h a (k*n)) (pos : 0 < k*n) (al : a%(k*n) = 0) :
    e.elems (.sp .global) k n a = some (blocks (fun d => cell h (a+d)) k n) := by
  apply block_at
  · rw [map,ite_eq_left al]
    exact ok 0 pos
  · intro d hd
    simp only [map,Nat.mod_one,ite_true,cell]
    have hit := ok d hd
    cases he : location h (a+d) <;> simp [he] at hit ⊢

theorem factor_heap (i : Nat) (ok : CoveredBytes s.heap a (k*n))
    (dv : k*n ∣ 16) (al : a%(k*n) = 0) :
    (s.env i).elems (.sp .global) k n a = some (blocks (fun d => cell s.heap (a+d)) k n) := by
  apply heap_blocks _ ok (Nat.pos_of_dvd_of_pos dv (by decide)) al
  intro al x
  change (s.batch.launch s.heap).allocLoc al x = _
  simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]

theorem factor_local_at (s : FactorJob) (i : Nat) {al : Nat} (d : al ∣ 16)
    (lo : stack ≤ a) (ub : a < stack+384) (ha : a % al = 0) :
    (s.env i).locate (.sp .local) al a = some (s.localAt i (a-stack)) := by
  have h : al ∣ a-stack :=
    Nat.dvd_sub (Nat.dvd_of_mod_eq_zero ha) (d.trans (by decide))
  change ((factorKernel s.wide s.body).vars 0).locate (i/32) (i%32) .local al a = _
  simp only [stack] at *
  simp [factorKernel,KDecoded.vars,Vars.locate,FactorJob.localAt,privatePlace,lo,ub,
    Nat.mod_eq_zero_of_dvd d,Nat.mod_eq_zero_of_dvd h]

theorem factor_stack (s : FactorJob) (i : Nat) (dv : k*n ∣ 16)
    (al : a%(k*n) = 0) (lo : stack ≤ a) (ub : a+k*n ≤ stack+384) :
    (s.env i).elems (.sp .local) k n a =
      some (blocks (fun d => s.localAt i (a+d-stack)) k n) := by
  have := Nat.pos_of_dvd_of_pos dv (by decide)
  apply block_at
  · rw [factor_local_at s i dv lo (by omega) al]; rfl
  · intro d hd
    exact factor_local_at s i (by decide) (by omega) (by omega) (Nat.mod_one _)

theorem checked_block {h : Heap} {allow : Nat → Nat → Bool} {d : Nat} {l : Word} {x : Loc}
    (ok : CoveredBytes h a (k*n))
    (pass : ∀ p j, a ≤ absAddr h p j → absAddr h p j < a+k*n → allow p j = true)
    (hl : l ∈ blocks (fun j => cell h (a+j)) k n) (hx : x ∈ l) :
    Dense.checkByte h d i allow x := by
  obtain ⟨j,hj,rfl⟩ := blocks_inside hl hx
  exact List.all_eq_true.mp (replay_span_check ok pass) _
    (List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.heap_blocks
#print axioms Flow.factor_heap
#print axioms Flow.factor_local_at
#print axioms Flow.factor_stack
#print axioms Flow.checked_block
end ExpLUT
