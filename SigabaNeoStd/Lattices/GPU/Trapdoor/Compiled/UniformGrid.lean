import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformLane

/-!
# Coverage and separation of the 64-thread launch
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

def serves (t : Id w) (i : ℕ) := first t ≤ i ∧ i < first t+4

theorem covers (hi : i < (139264+shortCount w)) : ∃ t : Id w, serves t i := by
  refine ⟨(⟨i/256,?_⟩,⟨i/4%64,?_⟩),?_⟩
  · have := offsets w
    omega
  · exact Nat.mod_lt _ (by decide)
  · change (i/256*64+i/4%64)*4 ≤ i ∧ i < (i/256*64+i/4%64)*4+4
    omega

theorem same {t u : Id w} (eq : first t = first u) : t = u := by
  have ht : t.2.val < 64 := t.2.isLt
  have hu : u.2.val < 64 := u.2.isLt
  unfold first at eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def assigned (w : ℕ) (i j : ℕ) :=
  if i < 139264 then 16400+i ≤ j ∧ j < 16400+i+4 else
    ((16400+1024*w)+i ≤ j ∧ j < (16400+1024*w)+i+4) ∨ ((16400+140288*w)+i ≤ j ∧ j < (16400+140288*w)+i+4)

theorem hit {j : ℕ} {l : Loc} (hl : key.field 4 j l) :
    payload w key i l ↔ assigned w i j := by
  have := offsets w
  have eq (k : ℕ) : key.field 4 k l ↔ k = j :=
    ⟨fun h => Buffer.unique h hl,fun h => h ▸ hl⟩
  unfold payload assigned
  split <;> simp only [four,leftField,secretField,eq] <;> omega

theorem owns_field {l : Loc} (hl : payload w key i l) : ∃ j, key.field 4 j l := by
  unfold payload at hl
  split at hl
  · rcases hl with h|h|h|h <;> exact ⟨_,h⟩
  · rcases hl with (h|h)|(h|h)|(h|h)|(h|h) <;> exact ⟨_,h⟩

theorem unique (t u : Id w) (l : Loc) (ht : payload w key (first t) l)
    (hu : payload w key (first u) l) : t = u := by
  obtain ⟨j,hj⟩ := owns_field ht
  have ht' := (hit (w := w) hj).mp ht
  have hu' := (hit (w := w) hj).mp hu
  have := first_lt t
  have := first_lt u
  have ta : first t%4 = 0 := Nat.mul_mod_left _ _
  have tb : first u%4 = 0 := Nat.mul_mod_left _ _
  have := offsets w
  apply same
  unfold assigned at ht' hu'
  split_ifs at ht' hu' <;> omega

theorem free (t : Id w) (l : Loc) (ht : payload w key (first t) l) : ¬key.outside l := by
  obtain ⟨j,hj⟩ := owns_field ht
  exact Buffer.apart hj

theorem separate (t : Id w) (l : Loc) (ht : payload w key (first t) l) :
    ¬(status w key).owns l := by
  intro st
  have := (hit (w := w) ((Buffer.maximum_owns l).mp st)).mp ht
  have := first_lt t
  have := offsets w
  unfold assigned at *
  split at * <;> omega

theorem extent (t : Id w) {j : ℕ} (hj : serves t j) :
    (j < 139264 → assigned w (first t) (16400+j)) ∧
    (139264 ≤ j → assigned w (first t) ((16400+1024*w)+j) ∧ assigned w (first t) ((16400+140288*w)+j)) := by
  have aligned : first t%4 = 0 := Nat.mul_mod_left _ _
  unfold serves at hj
  unfold assigned
  split <;> omega

open Classical in
noncomputable def limit (w : ℕ) (f : Tape) := if ∀ t : Id w, damage f (first t) = 0 then 0 else 1

theorem damage_le (f : Tape) (i : ℕ) : damage f i ≤ 1 := by
  have bound {q : ℕ} (v : Option (Fin q)) : missing v ≤ 1 := by
    unfold missing
    split <;> decide
  unfold damage
  split <;> simp only [contribution,max_le_iff] <;> exact ⟨bound _,bound _,bound _,bound _⟩

theorem upper (f : Tape) (t : Id w) : damage f (first t) ≤ limit w f := by
  unfold limit
  split
  · rename_i h
    exact (h t).le
  · exact damage_le _ _

theorem attained (f : Tape) : ∃ t : Id w, damage f (first t) = limit w f := by
  unfold limit
  split
  · rename_i h
    exact ⟨(⟨0,by unfold uniformBlocks; omega⟩,⟨0,by decide⟩),h _⟩
  · rename_i h
    obtain ⟨t,ht⟩ := not_forall.mp h
    exact ⟨t,by have := damage_le f (first t); omega⟩

def writes (key : Buffer) (t : Id w) := payload w key (first t)

theorem execute (h : Input w key coins heap f) :
    Maximum.Executes (machine w key coins heap) (touches (writes (w := w) key) (status w key))
      (fun x => (status w key).Has x.mem (limit w f) ∧
        ∀ t l, writes (w := w) key t l → x.mem l = key.image 4 (values w f) l) :=
  Maximum.complete (C := (kernel w).body) (R := key.outside)
    (result := fun t : Id w => damage f (first t)) (fun _ => rfl) (of_decide_eq_true rfl)
    free separate (fun l hl => Buffer.apart ((Buffer.maximum_owns l).mp hl)) unique
    ((Buffer.maximum_has _ _).mpr h.zero) (upper f) (attained (w := w) f) (lane h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
