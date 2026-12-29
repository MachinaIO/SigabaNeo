import PE.ExpLUT.AdaptiveMarks
import PE.ExpLUT.AdaptiveShift
import PE.ExpLUT.FFTColumn

/-!
# One merge sequence for a runtime exponent

Read the exponent once. Each level saves the current prefix before attempting
the two broadcasts and the twiddle. The angle mask selects that saved prefix
for every excess level, even when the pair supplied no broadcast values.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FloatingMerge

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds transfer transfer_run writes_succ writes_current writes_other
  writes_before writes_frame)
open RotatePlanes (Plane)
open AdaptiveShift (Prefix)

variable {D : Dims} {κ r R v d w n j : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D} {pair : Node}

/-- The pair may clobber J. Only the width marker L and angle mask O
are used after it, and the saved prefix lives in Z. -/
def PairSpec (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (pair : Node) : Prop :=
  ∀ {e : Env} {s : Bank D} {w j : ℕ} {x : Mem D}, Bounds D p e r R v →
    2^R ≤ span p → s "U" 0 = 1 → s "mid" 0 = ↑w → w ≤ R →
    e "level" = j → j < R → Has (s "X") 0 (2^R) x →
    ∃ t, Runs D κ p e pair s t ∧ Preserves s t ["X","Y","B","H","Q","tmp","A","V","J"] ∧
      (j+w < R → Has (t "Y") 0 (2^R) (MergeScan.broadcast (2^R) w j false x) ∧
        Has (t "X") 0 (2^R) (MergeScan.broadcast (2^R) w j true x))

def loopChanges := ["X","Y","Z","B","H","Q","tmp","A","V","J","Dg","direct","wrap","L","R"]

def changes := ["mid","period","block","O"] ++ loopChanges

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,loopChanges,localNames]

theorem kept (fr : Preserves s t changes) : Sweep.Kept s t :=
  ⟨congrFun (fr _ (by decide)) 0,fr _ (by decide),fun b => by cases b <;> exact fr _ (by decide)⟩

/-- The read at F+j is independent of the inner scan index. -/
theorem restore_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (level : e "level" = j) (hj : j < R) (mask : AdaptiveMarks.Mask s "O" R n) :
    ∃ t, Runs D κ p e restore s t ∧ Preserves s t ["X"] ∧
      ∀ i < 2^R, t "X" i = if n ≤ j then s "Z" i else s "X" i := by
  let out : Mem D := fun i => if s "O" (2^R+j) = 0 then s "X" i else s "Z" i
  have init : Sweep.writes s "X" 0 out = s := by simp [Sweep.writes]
  have run : Runs D κ p e restore (Sweep.writes s "X" 0 out) (Sweep.writes s "X" (2^R) out) := by
    refine Runs.loop (v := fun i => Sweep.writes s "X" i out) (sz := "F") h.f ?_
    intro i hi
    let a := bindVar e "c" i
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p a (cell b) := by
      simpa [FitsRef,a,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (h.toRoom.fits hb)
    have fo : FitsRef D κ p a (cell "O" "level" "F") := by
      have hr : R < 2^R := Nat.lt_two_pow_self
      have bound : 2^R+j+1 ≤ 3*span p := by omega
      simpa [FitsRef,a,cell,Index.eval,Size.eval,bindVar,h.f,level,cap_local
        (show "O" ∈ localNames by decide)] using bound
    have fx := fit "X" (by decide)
    have rs := Runs.sel (s := Sweep.writes s "X" i out) fx fo (fit "Z" (by decide)) fx
    rw [← writes_succ]
    simpa [a,Stripes.set,Stripes.get,cell,Index.eval,Size.eval,bindVar,h.f,level,
      writes_current,writes_other _ (show "O" ≠ "X" by decide),out] using rs
  rw [init] at run
  refine ⟨_,run,writes_frame _ _,?_⟩
  have one : (1 : ZMod D.q) ≠ 0 := by
    intro he
    have := BitPlanes.canonical D (fun _ => true) 0
    simp [BitPlanes.mask,he] at this
  intro i hi
  rw [writes_before out hi]
  by_cases le : n ≤ j <;> simp [out,mask j (by omega),le,one]

private theorem shorten (mark : ShiftScan.Marker s w (2^R)) : Prefix s w R := by
  have hr : R < 2^R := Nat.lt_two_pow_self
  exact fun i hi => mark i (by omega)

/-- Execute the same finish circuit on all levels. On a miss the actual
X bank is a valid input for the shift regardless of the pair's output. -/
private theorem finish_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (pref : Prefix s w R) (level : e "level" = j) (hj : j < R)
    (hn : n ≤ w) (fit : n+w ≤ R)
    (data : j+w < R → Has (s "Y") 0 (2^R) (MergeScan.broadcast (2^R) w j false x) ∧
      Has (s "X") 0 (2^R) (MergeScan.broadcast (2^R) w j true x))
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e AdaptiveShift.finish s t ∧ Preserves s t AdaptiveShift.changes ∧
      Prefix t w R ∧ (j < n → Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.merge (2^R) w j) ((c,x),y)).1.2) := by
  by_cases hit : j < n
  · obtain ⟨even,odd⟩ := data (by omega)
    obtain ⟨t,rt,mark,res⟩ := AdaptiveShift.finish_run (κ := κ) h alloc hu pref level
      (by omega) (by omega) even odd c y
    exact ⟨t,rt,res.frame,shorten mark,fun _ => res.out⟩
  · have ready := AdaptiveShift.level_ready (κ := κ) (w := w) h alloc (by omega) level hj
    obtain ⟨u,ru,res,mark⟩ := AdaptiveShift.runs_prefix ready hu pref (x := s "X")
      (by intro i _; rw [zero_add])
    have rt := Sweep.scan_run (κ := κ) (s := u) (z := "X") (.add "Y" "X")
      h.toRoom (by decide) (by decide) (by decide)
    refine ⟨_,.cons ru (.cons rt .nil),res.frame.again ((writes_frame _ _).more
      (by simp [AdaptiveShift.changes])),?_,fun lt => (hit lt).elim⟩
    unfold Prefix
    rw [writes_other _ (by decide)]
    exact shorten mark

/-- The active result is exactly a FlatPass merge. All higher levels
restore the previous prefix and still return the width marker. -/
theorem round_run (spec : PairSpec D κ p r R v pair)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (mid : s "mid" 0 = ↑w)
    (pref : Prefix s w R) (mask : AdaptiveMarks.Mask s "O" R n)
    (hn : n ≤ w) (fit : n+w ≤ R) (level : e "level" = j) (hj : j < R)
    (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (round pair) s t ∧ Preserves s t loopChanges ∧ Prefix t w R ∧
      Has (t "X") 0 (2^R) (if j < n then
        (FlatPass.exec (FlatPass.merge (2^R) w j) ((c,x),y)).1.2 else x) := by
  obtain ⟨a,ra,fa,save⟩ := transfer_run (κ := κ) (toBuf := "Z") (fromBuf := "X")
    h s (by decide) (by decide)
  obtain ⟨b,rb,fb,data⟩ := spec (s := a) (w := w) (x := x) h alloc
    (by rw [fa _ (by decide),hu]) (by rw [fa _ (by decide),mid]) (by omega)
    level hj (by rw [fa _ (by decide)]; exact input)
  have ab := fa.chain fb
  obtain ⟨u,ru,fu,pu,active⟩ := finish_run (κ := κ) h alloc (by rw [ab _ (by decide),hu])
    (by unfold Prefix; rw [ab _ (by decide)]; exact pref) level hj hn fit data c y
  have su := ab.chain fu
  have mo : AdaptiveMarks.Mask u "O" R n := by unfold AdaptiveMarks.Mask; rw [su _ (by decide)]; exact mask
  obtain ⟨t,rt,ft,atX⟩ := restore_run (κ := κ) h alloc level hj mo
  refine ⟨t,.cons ra (.cons rb (.cons ru (.cons rt .nil))),?_,?_,?_⟩
  · exact (su.chain ft).more (by simp [loopChanges,AdaptiveShift.changes])
  · unfold Prefix; rw [ft _ (by decide)]; exact pu
  · intro i hi
    rw [zero_add,atX i hi]
    by_cases hit : j < n
    · rw [ite_eq_right (Nat.not_le.mpr hit),ite_eq_left hit]
      simpa using active hit i hi
    · rw [ite_eq_left (Nat.le_of_not_lt hit),ite_eq_right hit,fu _ (by decide),fb _ (by decide)]
      simpa using (save i hi).trans (by simpa using input i hi)

/-- A fixed R rounds implement n logical merges. The only live marker
that the body writes is L, so its prefix is part of the invariant. -/
theorem loop_run (spec : PairSpec D κ p r R v pair)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (mid : s "mid" 0 = ↑w)
    (pref : Prefix s w R) (mask : AdaptiveMarks.Mask s "O" R n)
    (hn : n ≤ w) (fit : n+w ≤ R)
    (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (loop pair) s t ∧ Preserves s t loopChanges ∧ Prefix t w R ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec ((List.range n).flatMap (FlatPass.merge (2^R) w)) ((c,x),y)).1.2 := by
  let state := fun k => FlatPass.exec ((List.range k).flatMap (FlatPass.merge (2^R) w)) ((c,x),y)
  let I := fun j (u : Bank D) => Preserves s u loopChanges ∧ Prefix u w R ∧
    Has (u "X") 0 (2^R) (state (min j n)).1.2
  have init : I 0 s := by
    simp only [I,Nat.zero_min]
    exact ⟨fun _ _ => rfl,pref,input⟩
  have run : ∃ t, Runs D κ p e (loop pair) s t ∧ I R t := by
    refine Runs.loop_inv (I := I) (sz := "lgF") h.address init ?_
    rintro j hj u ⟨fr,pu,xu⟩
    have mu : AdaptiveMarks.Mask u "O" R n := by
      unfold AdaptiveMarks.Mask; rw [fr _ (by decide)]; exact mask
    obtain ⟨t,rt,ft,pt,xt⟩ := round_run spec (h.bind "level" j) alloc
      (by rw [fr _ (by decide),hu]) (by rw [fr _ (by decide),mid]) pu mu hn fit
      (by simp [bindVar]) hj xu (state (min j n)).1.1 (state (min j n)).2
    refine ⟨t,rt,fr.again ft,pt,?_⟩
    by_cases hit : j < n
    · have step : state (j+1) = FlatPass.exec (FlatPass.merge (2^R) w j) (state j) := by
        simp [state,List.range_succ,List.flatMap_append,FlatPass.exec_append]
      rw [min_eq_left (show j+1 ≤ n from hit),step]
      rw [ite_eq_left hit,min_eq_left hit.le] at xt
      exact xt
    · rw [min_eq_right (show n ≤ j+1 by omega)]
      rw [ite_eq_right hit,min_eq_right (Nat.le_of_not_lt hit)] at xt
      exact xt
  obtain ⟨t,rt,ft,pt,xt⟩ := run
  rw [min_eq_right (show n ≤ R by omega)] at xt
  exact ⟨t,rt,ft,pt,xt⟩

/-- No candidate index or parity binding is needed. This includes the
two merges at width four for the leaf exponent three. -/
theorem runs (spec : PairSpec D κ p r R v pair)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = ↑d) (hd : d+3 ≤ R)
    (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (node pair) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec ((List.range (d/2+1)).flatMap (FlatPass.merge (2^R) (d/2+d%2+2)))
          ((c,x),y)).1.2 := by
  obtain ⟨a,ra,ma⟩ := AdaptiveMarks.runs (κ := κ) h alloc hu word hd
  obtain ⟨b,rb,fb,mb,mask⟩ := AdaptiveMarks.angles_run (κ := κ) h alloc
    (by rw [ma.frame _ (by decide),hu]) ma.toReady (by omega) (by omega)
  have fr := ma.frame.chain fb
  obtain ⟨t,rt,ft,_,out⟩ := loop_run spec h alloc (by rw [fr _ (by decide),hu])
    mb.cols (fun i hi => mb.lower i (by omega)) mask (by omega) (by omega)
    (x := x) (by rw [fr _ (by decide)]; exact input) c y
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),
    (fr.chain ft).more (by simp [AdaptiveMarks.changes,changes,loopChanges]),out⟩

theorem runs_grid (spec : PairSpec D κ p r R v pair) (g : FlatTree.Shape)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = ↑g.e) (hd : g.e+3 ≤ R)
    (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (node pair) s t ∧ Preserves s t changes ∧ Sweep.Kept s t ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec ((List.range (FlatPass.rows g)).flatMap
          (FlatPass.merge (2^R) (FlatPass.cols g))) ((c,x),y)).1.2 := by
  obtain ⟨t,rt,fr,out⟩ := runs spec h alloc hu word hd input c y
  have width : FlatPass.cols g = g.e/2+g.e%2+2 := by
    unfold FlatPass.cols CoeffFFT.nextExp; omega
  rw [width]
  exact ⟨t,rt,fr,kept fr,out⟩

/-! ## Static writes and circuit checks -/

def writesOf (g : Implementation) (indices : List (String × Size)) (b : Node) :=
  (b.accesses g indices).filterMap fun a => if a.write then some a.ref.buf else none

def indices : List (String × Size) := [("level","lgF")]

/-- Check the declared frame against the destinations in the circuit itself.
The abstract pair needs its own static write check in addition to PairSpec. -/
theorem writes_checked (g : Implementation) (pair : Node)
    (hp : ∀ b ∈ writesOf g indices pair, b ∈ ["X","Y","B","H","Q","tmp","A","V","J"]) :
    ∀ b ∈ writesOf g [] (node pair), b ∈ changes := by
  have layout : (node pair).accesses g [] = AdaptiveMarks.node.accesses g [] ++
      (AdaptiveMarks.angles.accesses g [] ++ ((transfer "Z" "X").accesses g indices ++
        (pair.accesses g indices ++ (AdaptiveShift.finish.accesses g indices ++
          restore.accesses g indices)))) := by
    simp only [node,loop,round,Node.accesses,Node.accessesAll,List.append_nil,indices]
  have init : ∀ b ∈ writesOf g [] AdaptiveMarks.node ++ writesOf g [] AdaptiveMarks.angles,
      b ∈ changes := by
    change ∀ b ∈ ["mid","period","period","period","mid","mid","block",
      "tmp","L","tmp","L","tmp","J","tmp","J","tmp","O","tmp","O"], b ∈ changes
    decide
  have rest : ∀ b ∈ writesOf g indices (transfer "Z" "X") ++
      writesOf g indices AdaptiveShift.finish ++ writesOf g indices restore, b ∈ changes := by
    change ∀ b ∈ ["Z","L","R","L","L","L","B","H","B","B","direct","B","direct",
      "Dg","Dg","R","R","B","B","Dg","direct","wrap","direct","X","X","X"], b ∈ changes
    decide
  have sub : ∀ b ∈ ["X","Y","B","H","Q","tmp","A","V","J"], b ∈ changes := by decide
  intro b hb
  unfold writesOf at *
  rw [layout] at hb
  simp only [List.filterMap_append,List.mem_append] at hb init rest
  rcases hb with h|h|h|h|h|h
  · exact init b (.inl h)
  · exact init b (.inr h)
  · exact rest b (.inl (.inl h))
  · exact sub b (hp b h)
  · exact rest b (.inl (.inr h))
  · exact rest b (.inr h)

namespace Cost

def program (S : ℕ) (pair : Node) : Implementation where
  name := "Adaptive butterfly sequence"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("e",BitPlanes.Cost.exponent S),("choices",Sweep.bound S)]
  buffers := ("U" :: "spread" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Merge",["X","U","spread"],["X"],node pair⟩]

theorem ready (S κ : ℕ) (hs : 0 < S) (pair : Node) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S pair).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) ∧
    Sweep.L S κ ≤ span (Sweep.arena S κ) :=
  ⟨Bounds.of_dims hs rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Check the wrapper with the supplied body scoped under level. The
caller must also check Component uniqueness and ports jointly with the pair. -/
theorem valid (S : ℕ) (pair : Node)
    (body : pair.errors (program S pair) [] [] ["level","K","F","lgF","e","choices"] = [])
    (unique : (program S pair).implErrors = [])
    (ports : (program S pair).ops.flatMap Implementation.opErrors = []) :
    (program S pair).Valid := by
  let G := program S pair
  have full : G.errors =
      [] ++ G.implErrors ++ [] ++ [] ++ [] ++ G.ops.flatMap Implementation.opErrors ++
        [] ++ [] ++ (((node pair).errors G [] [] ["K","F","lgF","e","choices"]).map
          (fun msg => "algorithm Merge: " ++ msg) ++ []) := by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  have scope : (node pair).errors G [] [] ["K","F","lgF","e","choices"] =
      (pair.errors G [] [] ["level","K","F","lgF","e","choices"] ++ []) ++ [] := by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  change G.errors = []
  rw [full,scope]
  unfold G
  rw [unique,ports,body]
  rfl

def scratchBits (S κ : ℕ) (pair : Node) :=
  let g := program S pair
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U" && b.name != "spread")).map
    fun b => b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S κ : ℕ) (pair : Node) :
    scratchBits S κ pair = 54 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change (List.replicate 18 a).sum = _
  rw [List.sum_replicate,smul_eq_mul]
  unfold a
  ring

/-! ## Separating the cost of the supplied pair

Charge the pair under the actual level loop, including all head movements
and substituting the loop bound in its size expressions. The two loops
in this accounting share a single counter in the implementation.
-/

def pairLoop (pair : Node) := Node.loop "level" "lgF" pair

/-- Projection for pricing just the fixed operations in the wrapper. -/
def fixedOps : Node := .seq [AdaptiveMarks.node,AdaptiveMarks.angles,
  .loop "level" "lgF" (.seq [transfer "Z" "X",AdaptiveShift.finish,restore])]

section
variable (g : Implementation) (κ : ℕ) (e : Env)

private def price (b : Node) := (b.work g).eval κ e

private theorem const_eq {x : Size} {n : ℕ} (h : (x == Size.const n) = true) :
    x = Size.const n := by
  cases x with
  | const k =>
    change (k == n) = true at h
    rw [eq_of_beq h]
  | _ => contradiction

private theorem plus (x y : Size) :
    (Size.plus x y).eval κ e = x.eval κ e + y.eval κ e := by
  unfold Size.plus
  split
  · rename_i h; rw [const_eq h]; simp [Size.eval]
  · split
    · rename_i h; rw [const_eq h]; simp [Size.eval]
    · rfl

private theorem times (x y : Size) :
    (Size.times x y).eval κ e = x.eval κ e * y.eval κ e := by
  unfold Size.times
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h|h <;> rw [const_eq h] <;> simp [Size.eval]
  · split
    · rename_i h; rw [const_eq h]; simp [Size.eval]
    · split
      · rename_i h; rw [const_eq h]; simp [Size.eval]
      · rfl

private theorem replace (x : Size) (i : String) (w : Size) :
    (x.subst1 i w).eval κ e = x.eval κ (bindVar e i (w.eval κ e)) := by
  unfold Size.subst1
  induction x with
  | var b => by_cases h : b = i <;> simp [Size.subst,Size.eval,bindVar,h]
  | _ => simp_all only [Size.subst,Size.eval]

private theorem cons (b : Node) (bs : List Node) :
    price g κ e (.seq (b::bs)) = price g κ e b + price g κ e (.seq bs) := by
  unfold price
  rw [Node.work,Node.workAll,plus]
  rfl

private theorem repeat_price (b : Node) :
    let w := g.resolve "lgF"
    let n := w.eval κ e
    let env := bindVar e "level" n
    price g κ e (.loop "level" "lgF" b) =
      n * (price g κ env b + (roundGlue g "level" w b).eval κ env) := by
  dsimp only [price]
  rw [Node.work,times,replace,plus]

private theorem fold_price (xs : List Size) (a : Size) :
    (xs.foldl Size.plus a).eval κ e = a.eval κ e + (xs.map (Size.eval κ e)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,plus,List.map_cons,List.sum_cons,add_assoc]

private theorem glue (w : Size) (pair : Node) :
    (roundGlue g "level" w (round pair)).eval κ e + 1 =
      (roundGlue g "level" w pair).eval κ e +
      (roundGlue g "level" w (.seq [transfer "Z" "X",AdaptiveShift.finish,restore])).eval κ e := by
  have refs : (round pair).refs = (transfer "Z" "X").refs ++
      (pair.refs ++ (AdaptiveShift.finish.refs ++ (restore.refs ++ []))) := rfl
  have others : (Node.seq [transfer "Z" "X",AdaptiveShift.finish,restore]).refs =
      (transfer "Z" "X").refs ++ (AdaptiveShift.finish.refs ++ (restore.refs ++ [])) := rfl
  simp only [roundGlue,Size.sum,refs,others,fold_price,List.map_cons,List.map_append,
    List.sum_cons,List.sum_append,Size.eval]
  omega

/-- The extra R on the left accounts for the counter charged in both
projections. No hypothesis on references or costs of the pair is needed. -/
theorem split_work (pair : Node) :
    ((node pair).work g).eval κ e + (g.resolve "lgF").eval κ e =
      ((pairLoop pair).work g).eval κ e + (fixedOps.work g).eval κ e := by
  change price g κ e (node pair) + _ = price g κ e (pairLoop pair) + price g κ e fixedOps
  let w := g.resolve "lgF"
  let n := w.eval κ e
  have add := congrArg (n * ·) (glue g κ (bindVar e "level" n) w pair)
  have steps (u : Env) : price g κ u (round pair) = price g κ u pair +
      price g κ u (.seq [transfer "Z" "X",AdaptiveShift.finish,restore]) := by
    simp only [round,cons]; omega
  simp only [node,loop,pairLoop,fixedOps,cons,repeat_price,steps]
  dsimp only [n,w] at add
  simp only [Nat.mul_add,Nat.mul_one] at add ⊢
  omega

end

/-- The level index occurs in two nonlinear L addresses in the shift
and once with unit stride in the restore mask. -/
def expanded (F K R : Size) : Size :=
  let h := R+1
  let shift := AdaptiveShift.Cost.initial F K h + R*AdaptiveShift.Cost.perBit F K R h
  let moves := 1+2*K+2*K+2*K
  let finish := shift + F*((K+(K+K+K))+moves)
  let select := F*((K+K+K+K)+moves)
  let full := 3*F*K
  let glue := 1+full+full+2*K
  AdaptiveMarks.Cost.expanded K R +
    (AdaptiveMarks.Cost.angleCost K R + R*((F*K + (finish + select)) + glue))

theorem fixed_work (S : ℕ) (pair : Node) :
    fixedOps.work (program S pair) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S κ : ℕ) (pair : Node) :
    ((node pair).work (program S pair)).evalK κ + Sweep.R S κ =
      ((pairLoop pair).work (program S pair)).evalK κ +
        (expanded (Sweep.total S) (width S) (Sweep.addrBits S)).evalK κ := by
  rw [← fixed_work S pair]
  exact split_work (program S pair) κ (fun _ => 0) pair

theorem fixed_order (S : ℕ) (pair : Node) :
    IsTheta (fixedOps.work (program S pair)).evalK ⟨3,5⟩ := by
  rw [fixed_work]
  unfold Sweep.total Sweep.addrBits Sweep.bound width
  generalize addr S = j
  cases j <;> apply Size.order_sound <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem counter (S κ : ℕ) (pair : Node) :
    Sweep.R S κ ≤ ((pairLoop pair).work (program S pair)).evalK κ := by
  let g := program S pair
  change _ ≤ price g κ (fun _ => 0) (pairLoop pair)
  rw [pairLoop,repeat_price]
  apply Nat.le_mul_of_pos_right
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_left _ _)
  simp only [roundGlue,Size.sum,fold_price,List.map_cons,List.sum_cons,Size.eval]
  omega

/-- A bound on the pair loop suffices. Even a cheaper pair leaves the
fixed twiddle and restore work in the same order. -/
theorem order (S : ℕ) (pair : Node) {C k : ℕ}
    (hp : ∀ κ, k ≤ κ → ((pairLoop pair).work (program S pair)).evalK κ ≤
      C * (Rate.mk 3 5).fn κ) :
    IsTheta ((node pair).work (program S pair)).evalK ⟨3,5⟩ := by
  obtain ⟨A,m,ha,hm⟩ := fixed_order S pair
  refine ⟨C+A,max k m,by omega,?_⟩
  intro κ hk
  obtain ⟨u,l⟩ := hm κ (by omega)
  have bound := hp κ (by omega)
  have eq := exact_work S κ pair
  rw [← fixed_work S pair] at eq
  have cnt := counter S κ pair
  constructor
  · rw [Nat.add_mul]; omega
  · exact l.trans (Nat.mul_le_mul (by omega) (by omega))

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FloatingMerge
