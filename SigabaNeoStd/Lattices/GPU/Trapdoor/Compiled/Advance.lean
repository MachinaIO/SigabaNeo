import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceWrite

/-! # Complete execution of the runtime carry grid -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Rows
variable {s : Shape} {dst : ℕ} {R W : Loc → Prop} {heap : List Alloc}
  {f : Source} {u : Cell.Threads s}


private theorem start_run (h : s.Valid) (hi : x u < s.cells)
    (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (par : ∀ l, Word.Param l → R l) (r : ℕ → ℤ) :
    let P := prog s dst heap
    Through P u R W P.init (P.env u).start P.init (beginAt s dst (x u) 0 r) := by
  have lim := h.gap_le.1
  have g := (Cell.guard_eq h u).trans (decide_eq_false (not_le.mpr hi))
  let P := prog s dst heap
  have quo : AluOp.apply (.cvt 32 64 false)
      [AluOp.apply (.shr 64 false) [AluOp.apply (.mulWide 32 false) [s.gap,2863311531],36]] =
      skip s := by
    simpa only [AluOp.apply,Bool.false_eq_true,ite_false,show min (36 % 2^32) 64 = 36 by decide,
      skipCode,narrow,IntOp.wide] using skip_eq h
  let mid := point 20 [(4,dst),(10,x u),(11,262160),(16,dst),(17,s.gap),(18,0),(21,skip s)]
  have start : Through P u R W P.init (P.env u).start P.init mid := by
    refine through (C:=advance_kernel.body)
      (path:=.block 13 [.load dst,.load s.width,.load s.n] (.branch false
        (.block 6 [.load s.gap] .stop))) rfl ?_
    exact path%[1,Word.load_param a.dst par [],7,Word.load_param a.width par [],
      Word.load_param a.n par [],2,congrArg some g,1,Word.load_param a.gap par [],4,
      rfl,rfl,rfl,congrArg some (Cell.lane_eq h u),rfl,rfl,rfl,rfl,congrArg some quo,
      True.intro]
  have sh : ofInt 32 ((s.gap:ℤ) - ↑(skip s*24%2^32 : ℕ)) = shift s := by
    unfold ofInt shift skip
    omega
  have stop : (skip s+12)%2^32 = limit s := by unfold limit skip; omega
  have pos : 2^32-1-skip s%2^32 = index s 0 := by unfold index skip; omega
  have complement : ofInt 32 ((24:ℤ)-ofInt 32 ((s.gap:ℤ) - ↑(skip s*24%2^32 : ℕ))) =
      24-shift s := by
    rw [sh]; unfold ofInt shift; omega
  refine start.chain (through (C:=advance_kernel.body) (path:=.block 8 [] .stop) rfl ?_)
  exact path%[8,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some sh,congrArg some stop,
    congrArg some pos,congrArg some complement,rfl,True.intro]

private theorem inactive (h : s.Valid) (u : Cell.Threads s)
    (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (par : ∀ l, Word.Param l → R l) (out : s.cells ≤ x u) :
    let P := prog s dst heap
    Retired P u R W P.init (P.env u).start P.init := by
  have g := (Cell.guard_eq h u).trans (decide_eq_true out)
  refine retire (C:=advance_kernel.body)
    (path:=.block 13 [.load dst,.load s.width,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  exact path%[1,Word.load_param a.dst par [],7,Word.load_param a.width par [],
    Word.load_param a.n par [],2,congrArg some g,rfl,rfl,rfl]

private theorem loop (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (src : Input s dst heap) (adm : (call s dst heap).Admits advance_kernel) (hi : x u < s.cells)
    (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (allow : ∀ l, extra s l → R l)
    (old : before s (prog s dst heap).init f)
    (can : ∀ l, Word.touches (writes s (value s f) (x u)) l → W l) (j : ℕ) (hj : j < limit s) :
    let P := prog s dst heap
    let m := memory s P.init f (x u)
    Through P u R W (m j) (beginAt s dst (x u) j (term f (x u))) (m (limit s)) (point 134 []) := by
  have ok : ∀ k < planes, |term f (x u) k| ≤ 2^61 :=
    fun k hk => bound (old _ hi _ hk false).1 _
  have get := read (W:=W) h placed src adm hi hj a allow old
  have put := emit_run h placed o adm hi hj a (fun _ hl => allow _ (.inl hl)) can
  have path := (get.chain put).chain (tail_run rfl h hj dst (x u) (term f (x u)) ok)
  by_cases more : j+1 < limit s
  · rw [ite_eq_left more] at path
    exact path.chain (loop h placed o src adm hi a allow old can (j+1) more)
  · rw [ite_eq_right more,show j+1 = limit s by omega] at path
    exact path
termination_by limit s-j

theorem run (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (src : Input s dst heap) (adm : (call s dst heap).Admits advance_kernel)
    (old : before s (prog s dst heap).init f) :
    let P := prog s dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = updated s P.init (value s f)) (initial P) := by
  have a := arguments (heap:=heap) h (o.ptr_lt placed h)
  refine Word.scatter_grid (idx:=Rows.x) (C:=advance_kernel.body) (extra:=fun _ => extra s)
    (fun _ => rfl) (by decide) ?_ (fun _ hi => Cell.cover h hi)
    Cell.unique (fun _ hi _ hj => exclusive h hi hj)
    (fun _ hi _ _ hl => separate (contains h hi (le_refl _) hl)) ?_ ?_
  · intro i _ e he
    obtain ⟨_,_,_,rfl⟩ := mem.mp he
    rfl
  · intro u hi
    let W := Word.ownsList Rows.x s.cells (writes s (value s f)) u
    let R := fun l => extra s l ∨ W l
    have head := start_run (R:=R) (W:=W) h hi (a u) (fun _ he => .inl (.inl he)) (term f (x u))
    have body := loop (R:=R) (W:=W) h placed o src adm hi (a u)
      (fun _ hl => .inl hl) old (fun _ hl => ⟨hi,hl⟩) 0 (by unfold limit; omega)
    dsimp only [memory] at body
    rw [show target s 0 = 0 by unfold target; omega,
      show target s (limit s) = planes by unfold target limit planes; omega] at body
    refine (head.chain body).retire (C:=advance_kernel.body) (path:=.exit) (Live.refl rfl) rfl ?_
    exact ⟨rfl,rfl,rfl⟩
  · exact fun u out => inactive h u (a u) (fun _ hl => .inl (.inl hl)) out

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance
