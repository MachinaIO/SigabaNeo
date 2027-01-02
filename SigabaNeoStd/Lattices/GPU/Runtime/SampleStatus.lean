import SigabaNeoStd.Lattices.GPU.Runtime.Emitted
import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

/-! All output words have private owners. Rejection samplers additionally
publish one shared status via atomic maximum. The status is one precisely
when at least one logical draw fails, even when a single lane handles
several draws separated by the grid stride. -/
open Jobs
variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {C : List PInstr} {g : Jobs p} {t : p.Id} {i n : ℕ} {bad : ℕ → Bool}
  {M : Mem} {R W : Loc → Prop} {f : ℕ → ℕ}

def status (n : ℕ) (bad : ℕ → Bool) : UInt32 := if (List.range n).any bad then 1 else 0

theorem status_eq (n : ℕ) (bad : ℕ → Bool) :
    status n bad = 1 ↔ ∃ i < n, bad i = true := by
  simp [status,List.any_eq_true]

theorem status_cases (n : ℕ) (bad : ℕ → Bool) : status n bad = 0 ∨ status n bad = 1 := by
  unfold status;split <;> simp

abbrev target := Word.target 5 0 4 (.inl rfl)

theorem address (d : Device p P L C) (t : p.Id) :
    (P.env t).bytes (.sp .global) 4 4 L.statusAddr = some target.locs ∧
    IntOp.disp L.statusAddr = L.statusAddr := by
  have addr := (d.io t).view.status
  have b : L.statusAddr < 2^64 := by have := (d.io t).ok.status_bounds.2.1;omega
  rw [toNat_ofNat_lt b] at addr
  exact ⟨Word.single_bytes addr,IntOp.disp_eq b⟩

noncomputable def lane (bad : ℕ → Bool) (t : p.Id) (n : ℕ) : ℕ := by
  classical
  exact if ∃ j, Active t j ∧ j < n ∧ bad j = true then 1 else 0

theorem lane_begin (bad : ℕ → Bool) (t : p.Id) : lane bad t (p.index t) = 0 := by
  rw [lane,ite_eq_right]
  rintro ⟨j,h,b,_⟩
  exact (Nat.mod_le _ _).not_gt (h.2.symm ▸ b : j < j % p.step)

theorem lane_end (bad : ℕ → Bool) (t : p.Id) (hi : p.work ≤ i) :
    lane bad t i = lane bad t p.work := by
  classical
  have eq : (∃ j, Active t j ∧ j < i ∧ bad j = true) ↔
      ∃ j, Active t j ∧ j < p.work ∧ bad j = true := by
    constructor
    · rintro ⟨j,h,_,e⟩;exact ⟨j,h,h.1,e⟩
    · rintro ⟨j,h,b,e⟩;exact ⟨j,h,b.trans_le hi,e⟩
  exact if_congr eq rfl rfl

theorem lane_next (bad : ℕ → Bool) (pos : 0 < p.work) (hi : Active t i) :
    lane bad t i ⊔ (bad i).toNat = lane bad t (i+p.step) := by
  have b := p.step_pos pos
  classical
  have eq : (∃ j, Active t j ∧ j < i+p.step ∧ bad j = true) ↔
      (∃ j, Active t j ∧ j < i ∧ bad j = true) ∨ bad i = true := by
    constructor
    · rintro ⟨j,h,lt,v⟩
      by_cases e : j = i
      · right;exact e ▸ v
      · left;exact ⟨j,h,hi.earlier h lt e,v⟩
    · rintro (⟨j,h,lt,v⟩|v)
      · exact ⟨j,h,by omega,v⟩
      · exact ⟨i,hi,by omega,v⟩
  cases e : bad i
  · rw [e] at eq
    simp only [Bool.false_eq_true,or_false] at eq
    rw [show lane bad t (i+p.step) = lane bad t i from if_congr eq rfl rfl]
    exact Nat.max_eq_left (Nat.zero_le _)
  · have a := eq.mpr (.inr e)
    unfold lane
    rw [ite_eq_left a];split <;> rfl

theorem lane_le (bad : ℕ → Bool) (t : p.Id) :
    lane bad t p.work ≤ (status p.work bad).toNat := by
  rw [lane];split
  · next h =>
    obtain ⟨j,_,b,v⟩ := h
    rw [(status_eq _ _).mpr ⟨j,b,v⟩];decide
  · exact Nat.zero_le _

theorem exactMax (bad : ℕ → Bool) (pos : 0 < p.work) :
    ∃ t : p.Id, max 0 (lane bad t p.work) = (status p.work bad).toNat := by
  rcases status_cases p.work bad with e|e
  · obtain ⟨t,_⟩ := locate pos pos
    have := lane_le bad t
    rw [e] at this
    exact ⟨t,by rw [e,Nat.max_eq_right (Nat.zero_le _)];exact Nat.eq_zero_of_le_zero this⟩
  obtain ⟨j,b,v⟩ := (status_eq _ _).mp e
  obtain ⟨t,h⟩ := locate pos b
  exact ⟨t,by rw [e,lane,ite_eq_left ⟨j,h,b,v⟩];rfl⟩

def Local (P : Machine p.Id) (g : Jobs p) (bad : ℕ → Bool) (t : p.Id) (m : Mem) :=
  Maximum.Local P t target (g.read t) (g.write t) m (Maximum.halt P t) P.init
    (P.env t).start (lane bad t p.work)

theorem grid (d : Device p P L C) (free : independent C) (pos : 0 < p.work)
    (privateOut : ∀ i < p.work, ∀ l, g.owns i l → ¬stat l)
    (runs : ∀ t, ∃ m, Local P g bad t m ∧ g.Done f 0 t p.work m) :
    Executes P p.call.outputBytes (status p.work bad) (fun _ => (p.output f).encode) := by
  classical
  choose m run finish using runs
  let err := (status p.work bad).toNat
  let output := g.merge P.init m
  let N := Word.put output 5 0 4 err
  have nz : Word.At P.init 5 0 4 0 := ⟨by decide,fun j hj => by rw [Nat.zero_add,d.zero _ hj];simp [bits]⟩
  have val : Word.At N 5 0 4 err := by
    have z := Word.stored output 5 0 4 err
    rw [Nat.mod_eq_of_lt (show err < 2^(8*4) from UInt32.toNat_lt _)] at z
    exact z
  have privateWrite : ∀ t l, g.write t l → ¬stat l := by
    rintro t l ⟨i,hi,w⟩;exact privateOut _ hi.1 l w
  have total : Total P 1 (fun x => Ended P x ∧ x.mem = N) (Block.initial P) := by
    refine Maximum.grid (result:=fun t => lane bad t p.work) (read:=g.read) (write:=g.write)
      (w:=target) d.code free nz.target_has (Nat.zero_le _) (lane_le bad) (exactMax bad pos)
      ?_ (fun _ _ => Or.inr) ?_ (fun _ _ _ => g.unique) ?_ val.target_has ?_
    · intro t
      refine ⟨m t,run t,fun l w => ?_⟩
      exact (Word.frame _ (privateWrite t l w)).symm.trans (merge_at _ w)
    · rintro t l a (r|w)
      · obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp a;cases r
      · exact privateWrite t l w ((Word.target_owns _).mp a)
    · rintro l (⟨t,w⟩|w)
      · exact (g.permission (P:=P) w).1
      · obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp w;rfl
    · intro l miss ns
      exact (Word.frame _ (mt (Word.target_owns _).mpr ns)).symm.trans (merge_outside _ miss)
  refine total.mono (fun x h => ⟨h.1,readback (A:=P.init) pos finish ?_ ?_⟩)
  · intro j _
    rw [h.2]
    exact (Word.frame _ (by rintro ⟨_,_,e⟩;cases e)).symm
  · intro j b
    rw [h.2];simpa only [Nat.zero_add] using val.2 _ b

end SigabaNeo.Lattices.GPU.Runtime.Sample
