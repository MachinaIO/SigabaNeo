import ExpLUT.InitLayout

/-! Admission and checked launch from the ordinary dense packet. The job
equation is an equality of partial functions, valid also on failing bodies. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {a : Mode} {p : Args} {body : Code} {h : Heap} {fuel : Nat}

theorem Args.bounded (f : p.fits) (t : Task) :
    (p.words t).all (· < B) = true ∧
    Dense.pack (p.words t) < 256^(if t = .enc then 48 else 32) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := f
  have := Bool.toNat_le p.x
  have := Bool.toNat_le p.y
  have := Bool.toNat_le p.msg
  unfold B at *
  by_cases eq : t = .enc <;> simp [words,eq,Dense.pack,B] <;> omega

theorem admitted (a : Mode) (fit : p.fits) (heaps : heapOK h) :
    (a.batch p body fuel).accepted h = true := by
  obtain ⟨pos,size⟩ := a.size
  simp only [Batch.accepted,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,rfl⟩,?_⟩,heaps⟩,rfl⟩,?_⟩,rfl⟩
  · change decide ((a.n+31)/32 < 2^31 ∧ 32 ≤ 1024) = true
    apply decide_eq_true; omega
  · change (decide (Dense.pack (p.words a.task) < 256^(if a.task = .enc then 48 else 32)) &&
        (decide (a.n < 256^4) && true)) = true
    rw [decide_eq_true (Args.bounded fit a.task).2,decide_eq_true (by omega : a.n < 256^4)]
    rfl
  · change ((PTX.checkLaunchDirectives [] {grid := ((a.n+31)/32,1,1),block := (32,1,1),cluster := some (1,1,1)}).toOption == some (1,1,1)) = true
    have nz : (a.n+31)/32 ≠ 0 := by omega
    simp [PTX.checkLaunchDirectives,PTX.vol,nz,Nat.mod_one]
    rfl

variable {plan : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}

theorem job (ker : plan.kernel a.task.kind = a.kernel body)
    (heap : heapOK plan.heap) (fit : (a.task.args plan.toLayout).fits)
    (room : Dense.Room plan.toLayout (a.shape steps) st a.task.op a.n) :
    Checked.job plan (a.shape steps) m (st,.grid a.task.op a.n) =
      Checked.grid (a.batch (a.task.args plan.toLayout) body plan.fuel) plan.heap
        (a.out plan.toLayout steps st) a.n m := by
  have batch : Dense.batch plan a.task.kind ((a.task.args plan.toLayout).words a.task) a.n =
      a.batch (a.task.args plan.toLayout) body plan.fuel := by
    rw [Dense.batch,ker]; rfl
  have check : Checked.roomOK plan.toLayout (a.shape steps) st a.task.op a.n := by
    simp only [Checked.roomOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨room.1,?_⟩
    cases h : a.task <;> rfl
  simp only [Checked.job,packet,Option.bind_eq_bind,Option.bind_some,batch,
    (Args.bounded fit a.task).1,admitted a fit heap,check,Bool.and_self]
  rfl

def Mode.accept (a : Mode) (h : Heap) (out : List PEArray) (i : Nat) :=
  Dense.checkEvent h 32 i (fun k j => Dense.ownsByte out a.n i (absAddr h k j))
    (fun k j => Dense.readsByte out a.n i (absAddr h k j))

theorem padding_serial (tmpl : Template a body) (fit : p.fits) (fr : Fresh m)
    (budget : 26 ≤ fuel) (out : List PEArray) (is : List Nat)
    (range : ∀ i ∈ is, a.n ≤ i ∧ i < (a.n+31)/32*32) :
    Checked.serial (a.batch p body fuel) h (a.accept h out) is m = some (heapOnly m) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨pad,inside⟩ := range i List.mem_cons_self
    obtain ⟨g,exec,_⟩ := padding (h := h) (out := out) tmpl.guard fit fr inside pad budget
    rw [Checked.serial,ite_eq_left (show i < (a.batch p body fuel).grid*(a.batch p body fuel).dim from inside)]
    let w := a.world p body h out i m
    change (match run w fuel {pc := w.e.entry} with
      | none => none
      | some r => Checked.serial _ _ _ _ r.bytes) = _
    rw [exec]
    exact ih (fun j hj => range _ (List.mem_cons_of_mem i hj))

theorem different {d : Dense.Layout} {i j x : Nat}
    (hs : steps = 1 ∨ steps = 2) (room : Dense.Room d (a.shape steps) st a.task.op a.n)
    (ne : i ≠ j) (own : Dense.ownsByte (a.out d steps st) a.n i x) :
    x < B ∧ ¬peOwn (a.out d steps st) a.n j x ∧ ¬peRead (a.out d steps st) a.n j x := by
  have w : peOwn (a.out d steps st) a.n i x := by
    simpa [peOwn,Dense.ownsByte,PEArray.owns,List.any_eq_true] using own
  obtain ⟨_,bound,dis⟩ := pe_disjoint (a.disjoint hs room) ne w
  exact ⟨by simpa [Dense.world] using bound,dis⟩

end ExpLUT.InitPTX
