import PE.ExpLUT.Practical.IR.ApplySweep

/-! Compose the in-place sweeps into a strided matrix. The next slot sees the original white inputs. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


/-- The two-dimensional buffer is polynomial-major, in contrast
to the slot-major trap and lower banks. -/
def lane (n j i : Nat) := i*n+j

def Output.atSlot (u : Output) (m k j : Nat) : Application :=
  ⟨m,k,u.data.scale,(u.bank j).1,(u.bank j).2.matrix⟩

def runSlot (u : Output) (m k n j : Nat) (a : Matrix) : Program State :=
  (u.atSlot m k j).inPlace (lane n j) a

def runSlots (u : Output) (m k n : Nat) (a : Matrix) : Program State :=
  loop (runSlot u m k n) n 0 ⟨a,true⟩

namespace Output
variable (u : Output) (m k n : Nat) (a : Matrix)

def color (j i : Nat) := (u.atSlot m k j).result (a ∘ lane n j) i

def Valid := ∀ j < n, ∀ i < m+k, (u.color m k n a j i).valid = true

def Progress (j : Nat) (w : Matrix) :=
  ∀ t < n, ∀ i < m+k, w (lane n t i) =
    if t < j then u.color m k n a t i else a (lane n t i)

theorem lane_eq {n j t i r : Nat} (hj : j < n) (ht : t < n) :
    lane n t i = lane n j r ↔ i = r ∧ t = j := by
  constructor
  · intro h
    have p := congrArg (· % n) h
    have e : t = j := by
      simpa [lane,Nat.mul_comm _ n,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt ht] using p
    subst t
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h),rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem run_one {j : Nat} (hj : j < n) {w : Matrix} (prev : u.Progress m k n a j w) :
    Reaches (∀ i < m+k, (u.color m k n a j i).valid = true)
      (u.Progress m k n a (j+1)) (value (runSlot u m k n j w)) := by
  let s := u.atSlot m k j
  have ex := s.run (lane n j) w
    (fun _ _ _ _ eq => ((lane_eq hj hj).mp eq).1)
  have eq : ∀ i < m+k, s.result (w ∘ lane n j) i = u.color m k n a j i := by
    intro i hi
    exact congrArg value (s.reads hi
      (fun l hl _ => (prev j hj l hl).trans (ite_eq_right (by omega))))
  refine ex.weaken ?_ ?_
  · exact ⟨fun h i hi => (congrArg C.valid (eq i hi)).symm.trans (h i hi),
      fun h i hi => (congrArg C.valid (eq i hi)).trans (h i hi)⟩
  intro v ok t ht i hi
  by_cases hit : t = j
  · subst t
    rw [ite_eq_left (by omega)]
    exact (ok.2 i hi).trans (eq i hi)
  have outside : ∀ r < s.width, lane n t i ≠ lane n j r :=
    fun _ _ e => hit ((lane_eq hj ht).mp e).2
  rw [ok.1 _ outside,prev t ht i hi]
  simp only [show t < j+1 ↔ t < j by omega]

theorem run_all :
    Reaches (u.Valid m k n a)
      (fun v => ∀ j < n, ∀ i < m+k, v (lane n j i) = u.color m k n a j i)
      (value (runSlots u m k n a)) := by
  rw [runSlots,value_loop]
  have step := scan (fun j w => value (runSlot u m k n j w))
    (fun j => ∀ i < m+k, (u.color m k n a j i).valid = true)
    (u.Progress m k n a) n 0 ⟨a,true⟩
    (fun _ _ _ _ _ => by rw [ite_eq_right (by omega)])
    (fun _ _ h _ prev => u.run_one m k n a (by omega) prev)
  rw [Nat.zero_add] at step
  exact step.weaken ⟨fun h j hi => h.2 j (Nat.zero_le _) hi,fun h => ⟨rfl,fun i _ => h i⟩⟩
    (fun _ h j hj i hi => (h j hj i hi).trans (ite_eq_left hj))

end Output

end ExpLUT.LDL
