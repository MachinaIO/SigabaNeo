import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTies

/-! # Native execution of both decision kernels, including all retry paths -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits PtxSym.Block.Choice

set_option maxRecDepth 40960
set_option maxHeartbeats 6000000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


instance (p : Plan) (x : ℕ) : Decidable (p.early x) := by unfold early;infer_instance

def outcome (p : Plan) (d : Data) (x : ℕ) : Option Bool :=
  if p.early x then some false else
    let y := p.tail d x
    p.answer d x y (p.quick d x y)

def selected (p : Plan) (d : Data) (M : Mem) :=
  if d.drawFlag = p.mode.expected then
    p.endImage d (p.total d) (p.tail d (p.total d)) M (p.outcome d (p.total d))
  else M

def image (p : Plan) (d : Data) (M : Mem) :=
  if p.mode = .first ∧ d.keyFlag ≠ 0 then p.flag M d.keyFlag else p.selected d M

def statusOut (p : Plan) (d : Data) :=
  if p.mode = .first ∧ d.keyFlag ≠ 0 then d.keyFlag
  else if d.drawFlag = p.mode.expected then verdict (p.outcome d (p.total d))
  else d.drawFlag

theorem Link.post (b : p.Link heap d) :
    p.Post heap (p.prog heap).init (p.selected d (p.prog heap).init) (p.next d) := by
  unfold selected next
  split
  · refine b.classify (p.total_lt d) (fun h => ?_) ?_
    · rw [outcome,ite_eq_left h];rfl
    · intro h M fb
      rw [outcome,ite_eq_right h]
      exact b.respond fb _ _
  · exact p.stopped heap

theorem selected_outside (p : Plan) (d : Data) (M : Mem) (l : Loc) (miss : ¬p.own l) :
    p.selected d M l = M l := by
  unfold selected
  split
  · cases p.outcome d (p.total d) with
    | none => exact p.save_out d _ _ M l (fun a => miss (suspended_own _ a))
    | some v => exact (Word.frame _ (fun a => miss (status_own _ a))).symm
  · rfl

theorem Link.statusOut_at (b : p.Link heap d) :
    Word.At (p.image d (p.prog heap).init) 3 p.s.drawStatus 4 (p.statusOut d) := by
  unfold image statusOut selected
  split
  next h => exact p.atFlag _ (b.input.keyFlag h.1).1
  split
  · cases p.outcome d (p.total d) with
    | none => exact p.save_flag _ _ _ _
    | some v => exact p.atFlag _ (x:=verdict (some v)) (by cases v <;> decide)
  · exact b.input.drawFlag

theorem Link.run (b : p.Link heap d) {n : ℕ} (ok : isWritableAllocIdx n 3 = true) :
    let P := p.prog heap
    ∃ M, (∀ k i, M (.heap k i) = p.image d P.init (.heap k i)) ∧
      Total P n (fun y => Ended P y ∧ y.mem = M) (initial P) := by
  dsimp only
  unfold image
  split
  next h => exact ⟨_,fun _ _ => rfl,b.reject h.1 h.2 ok⟩
  next h =>
    obtain ⟨M,view,run⟩ := b.reduce (fun first => Classical.byContradiction fun bad => h ⟨first,bad⟩) ok
      b.post (p.selected_outside d _)
    refine ⟨M,?_,run⟩
    intro k i
    rw [view _ (fun u => u.alloc _ _ rfl)]
    apply shared_outside
    rintro ⟨_,w⟩
    obtain ⟨_,_,bad⟩ := owns w
    cases bad

/-- The full comparison is definitive on the last allowed refinement. -/
theorem terminates (p : Plan) (d : Data) (x : ℕ) (e : p.mode = .refill)
    (last : p.round = p.s.sampling.refinements) : p.outcome d x ≠ none := by
  unfold outcome
  split
  · exact nofun
  dsimp only
  unfold answer
  rw [e]
  cases p.quick d x (p.tail d x)
  · simp only [precise,last,ite_true]
    split <;> exact nofun
  · exact nofun
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
