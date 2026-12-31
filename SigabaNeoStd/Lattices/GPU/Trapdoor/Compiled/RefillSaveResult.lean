import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSave
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace

/-!
# The result of decision_refill_kernel from the join to the exit

A lane that reaches instruction 4066 stores the `Proposal::status` of its
comparison code. Only a tie also saves the request for the next round: the
sum and the bound always, the coin only in round zero. Every path stops in
front of the exit at instruction 4110, which the early returns at
instructions 524, 530 and 579 reach directly.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst (Request statusOf)
open DecisionFirst.Save (saved)
open WorkLayout

set_option maxRecDepth 64000
set_option maxHeartbeats 3300000

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
  {a : Request} {t : Id}
  {x y i j : ℕ} {p q e : UInt64} {v : ℕ → UInt64} {s : Thread} {M Z : Mem} {l : Loc}
  {result : Option Bool}

/-- The outcome reported by a comparison code. -/
def ofCode : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

theorem code_ofCode {code : ℕ} (h : code ≤ 2) : DecisionFirst.FP.code (ofCode code) = code := by
  obtain rfl|rfl|rfl : code = 0 ∨ code = 1 ∨ code = 2 := by omega
  all_goals rfl

/-- Bytes written by a tie: the sum and the bound, and the coin in round zero. -/
def saveWrites (base w : ℕ) (work : Buffer) (k : ℕ) : WriteSet := fun l =>
  (k = 0 ∧ coinBytes base w work l) ∨ wordBytes base w work l

/-- Bytes read by a tie: the arguments and, in round zero, the retained coin. -/
def saveReads (base w : ℕ) (work : Buffer) (k : ℕ) : WriteSet := fun l =>
  argsOnly l ∨ (k = 0 ∧ coinBytes base w work l)

/-- Bytes read from the join to the exit. -/
def reads (base w : ℕ) (work : Buffer) (k : ℕ) (result : Option Bool) : WriteSet := fun l =>
  argsOnly l ∨ (result = none ∧ k = 0 ∧ coinBytes base w work l)

/-- Bytes written from the join to the exit: the proposal status and, on a tie,
the saved request. -/
def writes (base w : ℕ) (draw work : Buffer) (k : ℕ) (result : Option Bool) : WriteSet := fun l =>
  draw.field 4 (drawStatus w) l ∨ (result = none ∧ saveWrites base w work k l)

theorem saveWrites_all (r : saveWrites base w work k l) : request base w work l :=
  r.elim (fun c => coinBytes_writes c.2) wordBytes_writes

theorem saveWrites_heap (r : saveWrites base w work k l) : ∃ b, l = .heap work.slot b :=
  request_heap (saveWrites_all r)

theorem status_saveReads (hd : draw.slot ≠ work.slot) (l : Loc)
    (r : draw.field 4 (drawStatus w) l) : ¬saveReads base w work k l := by
  rintro (c|⟨_,_,_,_,_,c⟩)
  · exact field_args l r c
  · obtain ⟨_,_,rfl⟩ := r
    exact hd (Loc.heap.inj c).1

/-- The status never overlaps the saved request. -/
theorem status_save (hd : draw.slot ≠ work.slot) (r : draw.field 4 (drawStatus w) l) :
    ¬saveWrites base w work k l := by
  intro c
  obtain ⟨_,rfl⟩ := saveWrites_heap c
  obtain ⟨_,_,c⟩ := r
  exact hd (Loc.heap.inj c).1.symm

/-- Instructions 4076 to 4109. A tied lane saves the request and reaches the exit. -/
theorem saveRun (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (old : k = 0 → Retained base w work M a) (hv : Holds v x y p q e)
        (hs : Abs s (σ.pc 4076) (held σ v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t (saveReads base w work k) M
        (final base w work a x y p q e) s z
        (saveWrites base w work k) ∧
      Abs z (σ.pc 4110) [] := by
  obtain ⟨b,test,hb⟩ := roundTest (t := t) h hm (final base w work a x y p q e) hs
  by_cases zero : k = 0
  · subst zero
    rw [ite_eq_left rfl] at hb
    obtain ⟨c,copy,hc⟩ := coinRun (t := t) (x := x) (y := y) (p := p) (q := q) (e := e)
      h hm (old rfl) hb
    obtain ⟨z,put,hz⟩ := wordRun (t := t) (a := a) h hm hv hc
    have all := (Lane.before (Block.Spec.inputs test fun _ => .inl) copy).follow put
      (fun _ => .inl) (fun _ r => coinBytes_args r)
    have same : saveWrites base w work 0 = fun l => coinBytes base w work l ∨ wordBytes base w work
        l :=
      funext fun _ => propext ⟨fun r => r.imp And.right id,fun r => r.imp (fun c => ⟨rfl,c⟩) id⟩
    rw [same]
    exact ⟨z,Block.Spec.inputs all fun _ r => r.imp id fun c => ⟨rfl,c⟩,hz⟩
  · rw [ite_eq_right zero] at hb
    obtain ⟨z,put,hz⟩ := wordRun (t := t) (a := a) h hm hv hb
    have same : saveWrites base w work k = wordBytes base w work :=
      funext fun _ => propext ⟨fun r => r.elim (fun c => (zero c.1).elim) id,.inr⟩
    rw [same]
    exact ⟨z,Block.Spec.inputs (test.before put) fun _ => .inl,hz⟩

/-- Instructions 4066 to 4109. The lane stores the status of the outcome, saves the
request when the outcome is undecided and reaches the exit. -/
theorem resultRun (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (old : result = none → k = 0 → Retained base w work M a)
        (hv : result = none → Holds v x y p q e)
    (hs : Abs s (σ.pc 4066) (joined σ (DecisionFirst.FP.code result) v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t (reads base w work k result) M
        (resultMem base w draw work a x y p q e result) s z (writes base w draw work k result) ∧
      Abs z (σ.pc 4110) [] := by
  obtain ⟨b,wr,hb⟩ := statusRun (t := t) h hm (DecisionFirst.code_le result) hs
  have first : Lane (σ.machine base w key draw work k heap) t (reads base w work k result) M
      (resultMem base w draw work a x y p q e result) s b (draw.field 4 (drawStatus w)) :=
    Block.Spec.inputs (DecisionFirst.recast wr fun _ r => (resultMem_status r).symm)
      fun _ => .inl
  by_cases tie : result = none
  · subst tie
    replace hb : Abs b (σ.pc 4076) (held σ v) := hb
    obtain ⟨z,sv,hz⟩ := saveRun (t := t) h hm (old rfl) (hv rfl) hb
    have all := first.follow
      (DecisionFirst.recast sv fun _ r =>
        (resultMem_save h.separate (saveWrites_all r)).symm)
      (fun _ r => r.imp id fun c => ⟨rfl,c⟩) (status_saveReads h.separate)
    have same : writes base w draw work k none =
        fun l => draw.field 4 (drawStatus w) l ∨ saveWrites base w work k l :=
      funext fun _ => propext ⟨fun r => r.imp id And.right,fun r => r.imp id fun w => ⟨rfl,w⟩⟩
    rw [same]
    exact ⟨z,all,hz⟩
  · have same : writes base w draw work k result = draw.field 4 (drawStatus w) :=
      funext fun _ => propext ⟨fun r => r.elim id fun w => (tie w.1).elim,.inl⟩
    have ne : DecisionFirst.FP.code result ≠ 2 := by
      rcases result with _|_|_ <;> first | exact (tie rfl).elim | decide
    rw [ite_eq_right ne] at hb
    rw [same]
    exact ⟨b,first,hb.sub fun _ _ r => nomatch r⟩

/-! ## The exit -/

theorem exit_code (σ : Shape) (base w : ℕ) :
    (σ.kernel base w).body[σ.pc 4110]? = some (none,.exit) := by
  cases σ <;> rfl

/-- Instructions 4066 to 4110. The lane reports its outcome, saves a tied request
and terminates. -/
theorem resultExit (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (old : result = none → k = 0 → Retained base w work M a)
        (hv : result = none → Holds v x y p q e)
    (hs : Abs s (σ.pc 4066) (joined σ (DecisionFirst.FP.code result) v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t (reads base w work k result) M
        (resultMem base w draw work a x y p q e result) s z (writes base w draw work k result) ∧
      z.pc = ((σ.machine base w key draw work k heap).env t).code.length ∧ z.fault = false := by
  obtain ⟨b,run,hb⟩ := resultRun (t := t) h hm old hv hs
  exact stop run hb (code_eq σ base w key draw work k heap t) (exit_code σ base w)

/-! ## Reading the result back -/

section Readback

variable
    (hz : ∀ l, writes base w draw work k result l → Z l = resultMem base w draw work a x y p q e
    result l)
include hz

/-- `Proposal::status` holds the status of the outcome. -/
theorem readStatus : draw.initialized Z 4 (drawStatus w) (statusOf (DecisionFirst.FP.code result))
    :=
  Buffer.readImage (f := fun _ => statusOf (DecisionFirst.FP.code result))
    (DecisionFirst.status_lt result)
    fun l r => (hz l (.inl r)).trans (resultMem_status r)

/-- On a tie the memory agrees with the saved request on every byte the save wrote. -/
theorem readSaved (hd : draw.slot ≠ work.slot) (tie : result = none) (l : Loc)
    (r : saveWrites base w work k l) : Z l = final base w work a x y p q e l :=
  (hz l (.inr ⟨tie,r⟩)).trans (resultMem_save hd (saveWrites_all r))

/-- Word `i` of the nineteen stored registers, truncated to 32 bits. -/
theorem readWord (hd : draw.slot ≠ work.slot) (tie : result = none) (hi : i < 19) :
    work.initialized Z 4 (sumIndex base w+i) (((saved x y p q e).getD i 0).toNat % 2^32) :=
  ⟨Nat.mod_lt _ (by decide),fun j hj => by
    rw [readSaved hz hd tie _ (.inr ⟨i,hi,j,hj,rfl⟩),atWord hi hj]⟩

/-- Round zero leaves coin word `i` in `Work::comparison`. -/
theorem readCoin (hd : draw.slot ≠ work.slot) (tie : result = none) (zero : k = 0) (hi : i < 3) :
    work.initialized Z 8 (coinIndex base w+i) (a.word i) :=
  ⟨a.fits i,fun j hj => by
    rw [readSaved hz hd tie _ (.inl ⟨zero,i,hi,j,hj,rfl⟩),atCoin hi hj]⟩

end Readback

/-! ## The request in terms of the sum and the bound -/

/-- The registers hold the eleven words of the sum `X` and the eight words of the
bound `Y` in their low halves. -/
structure Total (v : ℕ → UInt64) (X Y : ℕ) : Prop where
  sum : ∀ i < 11, (v i).toNat % 2^32 = Fixed.word X i
  bound : ∀ i < 8, (v (11+i)).toNat % 2^32 = Fixed.word Y i

variable {X Y : ℕ}

theorem word_shift (X i : ℕ) : Fixed.word (X/2^64) i = Fixed.word X (i+2) := by
  unfold Fixed.word
  rw [Nat.div_div_eq_div_mul,← pow_add,show 64+32*i = 32*(i+2) by omega]

theorem saved_sum (X Y : ℕ) (hi : i < 11) :
    ((saved (X/2^64) Y (u (Fixed.word X 0)) (u (Fixed.word X 1)) (u (Fixed.word X 10))).getD
      i 0).toNat % 2^32 = Fixed.word X i := by
  interval_cases i <;>
    first
    | exact DecisionFirst.word_small _ _
    | exact (DecisionFirst.word_small _ _).trans (word_shift X _)

theorem saved_bound (X Y : ℕ) (hi : i < 8) :
    ((saved (X/2^64) Y (u (Fixed.word X 0)) (u (Fixed.word X 1)) (u (Fixed.word X 10))).getD
      (11+i) 0).toNat % 2^32 = Fixed.word Y i := by
  interval_cases i <;> exact DecisionFirst.word_small _ _

theorem Total.holds (h : Total v X Y) :
    Holds v (X/2^64) Y (u (Fixed.word X 0)) (u (Fixed.word X 1)) (u (Fixed.word X 10)) := by
  intro i hi
  by_cases low : i < 11
  · rw [saved_sum X Y low]
    exact h.sum i low
  · obtain ⟨j,rfl⟩ : ∃ j, i = 11+j := ⟨i-11,by omega⟩
    rw [saved_bound X Y (by omega)]
    exact h.bound j (by omega)

/-- The final memory of a lane that entered with the sum `X` and the bound `Y`. Only
the bytes in `writes` are observable. -/
def totalMem (base w : ℕ) (draw work : Buffer) (a : Request) (X Y : ℕ) (result : Option Bool) : Mem
    :=
  resultMem base w draw work a (X/2^64) Y (u (Fixed.word X 0)) (u (Fixed.word X 1))
    (u (Fixed.word X 10)) result

/-- Instructions 4066 to 4110 for a lane holding the sum `X` and the bound `Y`. -/
theorem totalExit (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (old : result = none → k = 0 → Retained base w work M a) (hv : result = none → Total v X Y)
    (hs : Abs s (σ.pc 4066) (joined σ (DecisionFirst.FP.code result) v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t (reads base w work k result) M
        (totalMem base w draw work a X Y result) s z (writes base w draw work k result) ∧
      z.pc = ((σ.machine base w key draw work k heap).env t).code.length ∧ z.fault = false :=
  resultExit h hm old (fun tie => (hv tie).holds) hs

/-- A tie leaves the sum and the bound in the workspace. -/
theorem kept (hd : draw.slot ≠ work.slot)
    (hz : ∀ l, writes base w draw work k none l → Z l = totalMem base w draw work a X Y none l)
    (tape : ∀ i < 3, work.initialized Z 8 (coinIndex base w+i) (a.word i)) :
    DecisionFirst.Workspace base w work Z X Y a := by
  refine ⟨tape,fun i hi => ?_,fun i hi => ?_⟩
  · rw [← saved_sum X Y hi]
    exact readWord hz hd rfl (by omega)
  · rw [← saved_bound X Y hi,Nat.add_assoc]
    exact readWord hz hd rfl (by omega)

/-- A tie in round zero also leaves the coin in `Work::comparison`. -/
theorem keptCoin (hd : draw.slot ≠ work.slot)
    (hz : ∀ l, writes base w draw work 0 none l → Z l = totalMem base w draw work a X Y none l)
    (hi : i < 3) : work.initialized Z 8 (coinIndex base w+i) (a.word i) :=
  readCoin hz hd rfl rfl hi

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
