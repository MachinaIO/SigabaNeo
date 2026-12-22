import PE.ExpLUT.Practical.IR.ApplyCode

/-! In-place application, exact status and frame for any injective active layout. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


namespace Application
variable (s : Application) (addr : Nat → Nat) (x : Matrix)

/-- The injection is only required on live rows. No access is
permitted to change memory outside these addresses. -/
def Separate := ∀ i < s.width, ∀ j < s.width, addr i = addr j → i = j
def Frame (y : Matrix) := ∀ a, (∀ i < s.width, a ≠ addr i) → y a = x a

def Prefix (k : Nat) (y : Matrix) :=
  s.Frame addr x y ∧ ∀ i < s.width, y (addr i) =
    if s.position i < k then s.result (x ∘ addr) i else x (addr i)

def Complete (y : Matrix) :=
  s.Frame addr x y ∧ ∀ i < s.width, y (addr i) = s.result (x ∘ addr) i

theorem next_state (sep : s.Separate addr) {k : Nat} (hk : k < s.width)
    {y : Matrix} (prev : s.Prefix addr x k y) :
    Reaches ((s.result (x ∘ addr) (s.position k)).valid = true)
      (s.Prefix addr x (k+1)) (value (s.step addr k y)) := by
  have inbounds := s.range _ hk
  have read : s.entry (y ∘ addr) (s.position k) = s.entry (x ∘ addr) (s.position k) := by
    apply s.reads inbounds
    intro i hi h
    rw [s.twice] at h
    exact (prev.2 i hi).trans (ite_eq_right (by omega))
  rw [step,value_seq,read]
  unfold result
  split
  next bad =>
    exact ⟨by simp [value,bad.2],by intro h; contradiction⟩
  next good =>
    refine ⟨Iff.rfl,fun _ => ⟨?_,?_⟩⟩
    · intro a ha
      simp only [value,write,put,ite_eq_right (ha _ inbounds),prev.1 a ha]
    · intro i hi
      have eq : addr i = addr (s.position k) ↔ s.position i = k := by
        constructor
        · intro he; rw [sep i hi _ inbounds he,s.twice]
        · intro he; rw [← he,s.twice]
      simp only [value,write,put,eq,prev.2 i hi]
      split
      next hit => rw [← hit,s.twice,ite_eq_left (by omega)]; rfl
      next miss => simp only [show s.position i < k+1 ↔ s.position i < k by omega]

theorem run (sep : s.Separate addr) :
    Reaches (s.Ready (x ∘ addr)) (s.Complete addr x) (value (s.inPlace addr x)) := by
  rw [inPlace,value_loop]
  have base : s.Prefix addr x 0 x :=
    ⟨fun _ _ => rfl,fun i _ => by rw [ite_eq_right (by omega)]⟩
  have step := scan (fun k y => value (s.step addr k y))
    (fun k => (s.result (x ∘ addr) (s.position k)).valid = true)
    (s.Prefix addr x) s.width 0 ⟨x,true⟩ (fun _ => base)
    (fun _ _ h _ p => s.next_state addr x sep (by omega) p)
  rw [Nat.zero_add] at step
  refine step.weaken ?_ (fun y h => ⟨h.1,fun i hi =>
    (h.2 i hi).trans (ite_eq_left (s.range i hi))⟩)
  constructor
  · intro h i hi
    have z := h.2 _ (Nat.zero_le _) (s.range _ hi)
    rwa [s.twice] at z
  exact fun h => ⟨rfl,fun k _ hk => h _ (s.range _ hk)⟩

end Application

end ExpLUT.LDL
