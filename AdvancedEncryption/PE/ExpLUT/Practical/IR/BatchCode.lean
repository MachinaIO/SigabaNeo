import PE.ExpLUT.Practical.IR.ScaleCode

/-! One shared offline setup per key, followed by all coordinate-stable slot programs and a single publication test. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


abbrev Bank := Nat → Matrix × State
def emptyBank : Bank := fun _ => (fun _ => czero,⟨fun _ => czero,false⟩)

/-- The coordinate is the slot number, not a position in a set of
successful slots. Failed results are retained until the single
publication decision for the grid. -/
def collection (job : Nat → Program (Matrix × State)) : Nat → Program Bank
  | 0 => .ret emptyBank
  | n+1 => seq (collection job n) fun a => seq (job n) fun b =>
      .ret fun i => if i = n then b else a i

theorem collection_result (job : Nat → Program (Matrix × State)) (n i : Nat) (hi : i < n) :
    value (collection job n) i = value (job i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collection,value_seq,value_seq,value]
    split
    · subst i; rfl
    exact ih (by omega)

structure Output where
  data : Constants
  bank : Bank

def completed (n : Nat) (b : Bank) : Bool :=
  (List.range n).all fun i => (b i).2.ok

theorem completed_iff (n : Nat) (b : Bank) :
    completed n b = true ↔ ∀ i < n, (b i).2.ok := by
  simp [completed]

def Parameters.work (p : Parameters) (init : Nat → Matrix) (c : Constants) (i : Nat) :=
  (p.slot c i).program (init i)

def Parameters.batch (p : Parameters) (init : Nat → Matrix) : Program (Option Output) :=
  seq p.setup fun
    | none => .ret none
    | some c => seq (collection (p.work init c) p.length) fun b =>
      .ret (if completed p.length b then some ⟨c,b⟩ else none)

theorem batch_abort (p : Parameters) (init : Nat → Matrix) (h : value p.setup = none) :
    value (p.batch init) = none := by
  rw [Parameters.batch,value_seq,h]; rfl

theorem batch_success {p : Parameters} {c : Constants} (init : Nat → Matrix)
    (setup : value p.setup = some c) :
    (value (p.batch init)).isSome ↔
      ∀ i < p.length, Success p.rows (gramMatrix (p.slot c i)) := by
  rw [Parameters.batch,value_seq,setup,value_seq,value]
  simp only [Option.isSome_iff_exists]
  have eq : completed p.length (value (collection (p.work init c) p.length)) ↔
      ∀ i < p.length, Success p.rows (gramMatrix (p.slot c i)) := by
    rw [completed_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [collection_result _ _ _ hi]
    exact (slot_result _ _).status
  rw [← eq]
  split <;> simp_all

theorem batch_slots {p : Parameters} {init : Nat → Matrix} {out : Output}
    (pub : value (p.batch init) = some out) :
    value p.setup = some out.data ∧ ∀ i < p.length,
      (p.slot out.data i).publish (init i) = some ((out.bank i).1,(out.bank i).2.matrix) := by
  rw [Parameters.batch,value_seq] at pub
  cases h : value p.setup with
  | none => rw [h,value] at pub; contradiction
  | some c =>
    rw [h,value_seq,value] at pub
    split at pub
    next ok =>
      replace pub := Option.some.inj pub
      subst out
      refine ⟨rfl,?_⟩
      intro i hi
      have good := (completed_iff _ _).mp ok i hi
      dsimp only
      rw [collection_result _ _ _ hi] at good ⊢
      rw [Slot.publish]
      have he : (value ((p.slot c i).program (init i))).2.ok = true := good
      simp only [he,ite_true,Parameters.work]
    contradiction

end ExpLUT.LDL
