import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillReport

/-!
# Complete execution of the compiled refill, including skipped proposals
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open PtxSym.Block.Choice
open Arrays (coinAddr lowAddr highAddr region coinWord lowWord highWord six)
variable {L U : ℕ} {v : ℕ → UInt64} {W : WriteSet} {H : Thread → Prop}

open DecisionFirst (combined threadZero statusOf)
open WorkLayout
variable {l : Loc} {Y : ℕ} {result : Option Bool}

theorem local_writes {l : Loc} (e : updated base w draw work k X f a l) :
    externalByte l ∧ (stable l → Save.writes base w draw work k (outcome base k X f a) l) := by
  have field (i : ℕ) (r : region i l) :
      externalByte l ∧ (stable l → Save.writes base w draw work k (outcome base k X f a) l) :=
    ⟨region_ext _ _ r,fun u => (region_free _ _ r u).elim⟩
  have heap (u : Save.writes base w draw work k (outcome base k X f a) l) :
      externalByte l ∧ (stable l → Save.writes base w draw work k (outcome base k X f a) l) :=
    ⟨stable_ext _ (writes_stable _ u),fun _ => u⟩
  rcases e with e|e
  · exact ⟨e.elim (both_ext _) (region_ext _ _),fun u => (basics_free _ e u).elim⟩
  unfold branchWrites at e
  split at e
  · rcases e with r|e
    · exact field _ r
    unfold extra at e
    split at e
    · exact heap e
    · exact e.elim (field _) heap
  · exact heap e

theorem includes_writes (e : Save.writes base w draw work k (outcome base k X f a) l) :
    updated base w draw work k X f a l := by
  right
  unfold branchWrites
  split
  · right
    unfold extra
    split
    · exact e
    · exact .inr e
  · exact e

theorem private_area (h : area 0 l) : ¬externalByte l := by
  obtain ⟨_,e⟩ := h
  obtain ⟨_,_,rfl⟩ := owns e
  exact id

theorem resume_coin (h : σ.Input base w key draw work k heap f a)
    (keep : ∀ l, stable l → ¬Save.writes base w draw work k result l →
      N l = (σ.machine base w key draw work k heap).init l) (i : ℕ) (hi : i < 3) :
    work.initialized N 8 (coinIndex base w+i) (a.word i) := by
  obtain ⟨small,val⟩ := h.previous.coins i hi
  refine ⟨small,fun j hj => ?_⟩
  have mem : work.field 8 (coinIndex base w+i)
      (.heap work.slot (work.offset+8*(coinIndex base w+i)+j)) :=
    ⟨j,hj,rfl⟩
  refine (keep _ (stable_field _ mem) ?_).trans (val j hj)
  rintro (⟨_,_,eq⟩|⟨_,(⟨r,_⟩|u)⟩)
  · exact h.separate (Loc.heap.inj eq.symm).1
  · have := h.round; omega
  · exact Save.wordBytes_coin u ⟨i,hi,mem⟩

def Reply (base w : ℕ) (draw work : Buffer) (k : ℕ) (a : Request) (X Y : ℕ) (o : Option Bool)
    (m n : Mem) :=
  draw.initialized n 4 (drawStatus w) (statusOf (DecisionFirst.FP.code o)) ∧
  (o = none → DecisionFirst.Workspace base w work n X Y a) ∧
  ∀ l, stable l → ¬Save.writes base w draw work k o l → n l = m l

theorem readback (h : σ.Input base w key draw work k heap f a)
    (seen : ∀ l, Save.writes base w draw work k result l →
      N l = Save.totalMem base w draw work a X Y result l)
    (keep : ∀ l, stable l → ¬Save.writes base w draw work k result l →
      N l = (σ.machine base w key draw work k heap).init l) :
    Reply base w draw work k a X Y result (σ.machine base w key draw work k heap).init N := by
  refine ⟨Save.readStatus seen,?_,keep⟩
  rintro rfl
  exact Save.kept h.separate seen (resume_coin h keep)

/-- A requested refinement. Every schedule writes the same status, preserves
the original three coin words, and leaves the next accumulator and tail on a tie. -/
theorem Shape.Input.execute (h : σ.Input base w key draw work k heap f a) (ok : a.status = 5)
    (hU : upper base (f.acc 11) f a < 2^232) :
    let P := σ.machine base w key draw work k heap
    let x := f.acc 11
    Maximum.Executes P (combined (updated base w draw work k x f a) threadZero)
      (fun y => Reply base w draw work k a x (span f a) (outcome base k x f a) P.init y.mem) := by
  classical
  intro P x
  let A := start σ base w key draw work k heap f
  let W := updated base w draw work k x f a
  let F : Mem := fun l => if W l then report base w draw work k x f a l else A l
  have hold (l) (e : W l) : F l = report base w draw work k x f a l := ite_eq_left e
  have intact : Intact σ base w key draw work k heap A := scratch_eq f 10 P.init
  have go : Dispatch σ P work f W A F := by
    intro s hs
    obtain ⟨b,p,hb⟩ := h.inspect (X := x) (N := A) intact hs
    rw [ite_eq_left ok] at hb
    exact Choice.Single.before (Block.Spec.inputs p stable_ext)
      ((h.decide intact hU hb).change (.refl _) (fun l e => (hold l e).symm))
  have raw := h.run go (fun _ e => (local_writes e).1)
    (fun _ e => (ite_eq_right (fun p => private_area e (local_writes p).1)).symm)
  obtain ⟨m,run⟩ := raw
  refine ⟨m,run.map ?_⟩
  rintro z ⟨done,output,idle⟩
  refine ⟨done,readback h ?_ ?_,idle⟩
  · intro l e
    have u := includes_writes e
    exact (output l (.inr u)).trans ((hold l u).trans (report_heap _ (writes_stable _ e)))
  · intro l e free
    apply idle
    rintro (u|u)
    · exact private_area u (stable_ext l e)
    · exact free ((local_writes u).2 e)

/-- All other statuses leave the proposal and scratch workspace alone. -/
theorem Shape.Input.skipped (h : σ.Input base w key draw work k heap f a) (skip : a.status ≠ 5) :
    let P := σ.machine base w key draw work k heap
    Maximum.Executes P (combined blank threadZero)
      (fun y => ∀ l, stable l → y.mem l = P.init l) := by
  intro P
  let A := start σ base w key draw work k heap f
  have intact : Intact σ base w key draw work k heap A := scratch_eq f 10 P.init
  have go : Dispatch σ P work f blank A A := by
    intro s hs
    obtain ⟨b,p,hb⟩ := h.inspect (X := f.acc 11) (N := A) intact hs
    rw [ite_eq_right skip] at hb
    obtain ⟨z,q,hz⟩ := stop p hb (Save.code_eq σ base w key draw work k heap headLane)
        (Save.exit_code σ base w)
    exact Single.plain (Block.Spec.inputs q stable_ext) hz
  obtain ⟨m,run⟩ := h.run go (fun _ e => e.elim) (fun _ _ => rfl)
  refine ⟨m,run.map ?_⟩
  rintro z ⟨done,_,idle⟩
  refine ⟨done,fun l e => idle l ?_,idle⟩
  exact fun u => private_area (u.resolve_right (fun b => b.elim)) (stable_ext l e)

/-- A requested refinement of the kernel compiled for the base and the width. -/
theorem execute (h : Input base w key draw work k heap f a) (ok : a.status = 5)
    (hU : upper base (f.acc 11) f a < 2^232) :
    let P := machine base w key draw work k heap
    let x := f.acc 11
    Maximum.Executes P (combined (updated base w draw work k x f a) threadZero)
      (fun y => Reply base w draw work k a x (span f a) (outcome base k x f a) P.init y.mem) :=
  h.shaped.execute ok hU

/-- All other statuses leave the proposal and scratch workspace alone. -/
theorem skipped (h : Input base w key draw work k heap f a) (skip : a.status ≠ 5) :
    let P := machine base w key draw work k heap
    Maximum.Executes P (combined blank threadZero)
      (fun y => ∀ l, stable l → y.mem l = P.init l) :=
  h.shaped.skipped skip

theorem Input.total (h : Input base w key draw work k heap f a) (j : ℕ) :
    |Reduction.block (f.parts j)| < 2^127 := h.shaped.total j

theorem Input.total_eq (h : Input base w key draw work k heap f a) (j : ℕ) :
    f.total j = (f.sum + ∑ i ∈ Finset.range j, Reduction.block (f.parts i)*2^(24*i) : ℤ) % 2^352 :=
  h.shaped.total_eq j

theorem Input.acc_zero (h : Input base w key draw work k heap f a) : f.acc 0 = f.sum :=
  h.shaped.acc_zero

theorem Input.acc_succ (h : Input base w key draw work k heap f a) (j : ℕ) :
    f.acc (j+1) = update (f.acc j) (Reduction.block (f.parts j)) j := h.shaped.acc_succ j

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
