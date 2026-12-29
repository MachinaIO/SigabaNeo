import PE.ExpLUT.FFTAttempt
import PE.ExpLUT.FlatFold
import PE.ExpLUT.BitPlanes

/-!
# Inverse fold over the entire FFT allocation

After generating H, the address counter B is free for a shifted
copy that supplies the backward stream. The forward stream
reads X before any writes to X. Selection can overwrite the backward
stream at its own cursor. The borrow lives in Dg and H[0] supplies
the zero used to clear it.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FoldScan
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds Choice scanTo)
open CoeffFFT (tab_at)
open FlatFold (streamTurn sweep)

variable {D : Dims} {κ r R v z a d j : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D} {b : Size}

def changes := ["X","B","Dg","H"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

theorem kept (fr : Preserves s t changes) : Sweep.Kept s t :=
  ⟨congrFun (fr _ (by decide)) 0,fr _ (by decide),fun side => by
    cases side <;> exact fr _ (by decide)⟩

private theorem mask_zero (D : Dims) (f : ℕ → Bool) (i : ℕ) :
    BitPlanes.mask D f i = 0 ↔ f i = false := by
  constructor
  · intro he
    have hh := BitPlanes.canonical D f i
    rw [he] at hh
    cases h : f i <;> simp_all
  · intro he
    simp [BitPlanes.mask,he]

private theorem atCell (buf : String) (i : ℕ) :
    (cell buf).idx.eval κ (bindVar e "c" i) = i := by simp [cell,Index.eval,Size.eval,bindVar]

private theorem fits {i : ℕ} {buf : String} (h : Bounds D p e r R v)
    (hi : i < 2^R) (hb : buf ∈ localNames) :
    FitsRef D κ p (bindVar e "c" i) (cell buf) := by
  unfold FitsRef
  rw [atCell]
  exact ⟨hi.trans_le (h.toRoom.fits hb),by decide⟩

/-- Both reads fit in local storage. Only the selected read needs to
come from the input prefix, even at the ends of the allocation. -/
theorem neighbors_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ev : b.eval κ e = d) (stable : ∀ i < 2^R, b.eval κ (bindVar e "c" i) = d)
    (hd : d < R) (input : Has (s "X") 0 (2^R) x)
    (dir : Has (s "H") 0 (2^R) (BitPlanes.plane D d)) :
    ∃ t, Runs D κ p e (neighbors b) s t ∧ Preserves s t ["B"] ∧
      Has (t "B") 0 (2^R) (fun i => x (i ^^^ 2^d)) := by
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have fx : FitsRef D κ p e (ptr "X") (2^R) :=
    ⟨by change 0+2^R ≤ 3 * span p; omega,Nat.two_pow_pos _⟩
  have fd : FitsRef D κ p e (ptr "B" (.pow2 b)) (2^R) := by
    refine ⟨?_,Nat.two_pow_pos _⟩
    change 2^(b.eval κ e)+0+2^R ≤ 3 * span p
    rw [ev]
    omega
  let w := writeRange s "B" (2^d) (2^R) (s "X")
  have cp : Runs D κ p e (.copy (ptr "B" (.pow2 b)) (ptr "X") "F") s w := by
    simpa [w,ptr,Index.eval,Size.eval,ev] using Runs.copy (s := s) (sz := "F") h.f fd fx
  have fr : Preserves s w ["B"] := fun y hy => Function.update_of_ne (by simpa using hy) _ _
  let y : Mem D := fun i => x (i ^^^ 2^d)
  have init : Sweep.writes w "B" 0 y = w := by simp [Sweep.writes]
  refine ⟨Sweep.writes w "B" (2^R) y,.cons cp (.cons ?_ .nil),
    fr.again (Sweep.writes_frame _ _),fun _ hi => by rw [zero_add]; exact Sweep.writes_before _ hi⟩
  nth_rw 1 [← init]
  refine Runs.loop (v := fun i => Sweep.writes w "B" i y) (sz := "F") h.f ?_
  intro i hi
  have idx : (ahead b).idx.eval κ (bindVar e "c" i) = 2^d+i := by
    simp [ahead,cell,Index.eval,Size.eval,bindVar,stable i hi]
  have fa : FitsRef D κ p (bindVar e "c" i) (ahead b) := by
    unfold FitsRef
    rw [idx]
    exact ⟨show 2^d+i+1 ≤ 3 * span p by omega,by decide⟩
  have f := fits (κ := κ) (buf := "B") h hi (by decide)
  have sel := Runs.sel (s := Sweep.writes w "B" i y) f
    (fits (buf := "H") h hi (by decide)) f fa
  simp only [Stripes.set,Stripes.get,idx,atCell] at sel
  rw [← Sweep.writes_succ]
  change Runs _ _ _ _ _ _ (put _ "B" i (if Sweep.writes w "B" i y "H" i = 0 then
    Sweep.writes w "B" i y "X" (2^d+i) else Sweep.writes w "B" i y "B" i)) at sel
  have hh := dir i hi
  rw [zero_add] at hh
  rw [Sweep.writes_current,Sweep.writes_current,Sweep.writes_other _ (by decide),
      fr "X" (by decide),fr "H" (by decide),hh,BitPlanes.plane] at sel
  simp only [mask_zero] at sel
  have hj := BitStage.flip_lt hd hi
  have read := input _ hj
  rw [zero_add] at read
  cases ht : i.testBit d with
  | false =>
    conv at read => lhs; rw [BitStage.flip_up ht,add_comm i]
    simpa only [ht,ite_true,read,y] using sel
  | true =>
    have back : w "B" (2^d+(i ^^^ 2^d)) = x (i ^^^ 2^d) := by
      simp [w,writeRange,hj,read]
    rw [BitStage.flip_down ht] at back
    simpa [ht,back,y] using sel

def stageChanges := ["X","B","H"]

/-- The arithmetic stages are unconditional. A route reads Dg before
the borrow update, and leaves both planes available to that update. -/
theorem stage_run (op : BitStage.Mode) (gate : ℕ → Bool)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ev : b.eval κ e = d) (stable : ∀ i < 2^R, b.eval κ (bindVar e "c" i) = d)
    (hd : d < R) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x)
    (mask : op = .route → Has (s "Dg") 0 (2^R) (BitPlanes.mask D gate))
    (full : op ≠ .route → ∀ i, gate i = true) :
    ∃ t, Runs D κ p e (stage op b) s t ∧ Preserves s t stageChanges ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D d) ∧
      Has (t "X") 0 (2^R) (CoeffFFT.tab (2^R) 0 (BitStage.stage op d gate x)) := by
  obtain ⟨u,ru,fu⟩ := BitPlanes.run (dst := "H") (len := "F") h.k hu h.f h.space
    (h.toRoom.fits (by decide)) (by decide) (by decide) stable
  have xu : Has (u "X") 0 (2^R) x := by rw [fu.frame _ (by decide)]; exact input
  obtain ⟨w,rw',fw,hw⟩ := neighbors_run h alloc ev stable hd xu fu.data
  have upd := Sweep.scan_run (κ := κ) (s := w) (z := "X") (update op)
    h.toRoom (by decide) (by decide) (by cases op <;> decide)
  have fr := fu.frame.chain fw
  refine ⟨_,.cons ru (.cons rw' (.cons upd .nil)),
    (fr.chain (Sweep.writes_frame _ _)).more (by simp [stageChanges]),?_,?_⟩
  · rw [Sweep.writes_other _ (by decide), fw _ (by decide)]
    exact fu.data
  · intro i hi
    rw [zero_add,Sweep.writes_before _ hi,tab_at _ _ hi]
    have hx := input i hi
    have hy := hw i hi
    rw [zero_add] at hx hy
    cases op with
    | route =>
      have hg := mask rfl i hi
      rw [zero_add] at hg
      simp only [update,Sweep.LaneOp.val,fr "X" (by decide),fr "Dg" (by decide),
        hx,hy,hg,mask_zero,BitStage.stage_route]
      cases gate i <;> rfl
    | plus | minus =>
      simp [update,Sweep.LaneOp.val,fr "X" (by decide),hx,hy,BitStage.stage,
        full (by intro he; cases he) i,BitStage.combine]

private theorem room_bits (h : Bounds D p e r R v) (hc : Choice e v z a) :
    z+2+a+2+(z+2) < R := by
  have := h.spare
  have := hc.ltz
  have := hc.lta
  omega

private theorem rows_eval (hc : Choice e v z a) (κ : ℕ) :
    rows.eval κ e = z+2+1 := by simp [rows,beta,Size.eval,hc.index]

/-- The direction plane at address zero is a canonical zero. Reusing
it avoids a separate zero bank and its initialization scan. -/
private theorem clear_run {c : ℕ → Bool} (h : Bounds D p e r R v)
    (dir : Has (s "H") 0 (2^R) (BitPlanes.plane D d))
    (carry : Has (s "Dg") 0 (2^R) (BitPlanes.mask D c)) :
    ∃ t, Runs D κ p e clearBorrow s t ∧ Preserves s t ["Dg"] ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (fun i => c i && !(i.testBit d))) := by
  let y := BitPlanes.mask D (fun i => c i && !(i.testBit d))
  have init : Sweep.writes s "Dg" 0 y = s := by simp [Sweep.writes]
  refine ⟨Sweep.writes s "Dg" (2^R) y,?_,Sweep.writes_frame _ _,
    fun _ hi => by rw [zero_add]; exact Sweep.writes_before _ hi⟩
  nth_rw 1 [← init]
  refine Runs.loop (v := fun i => Sweep.writes s "Dg" i y) (sz := "F") h.f ?_
  intro i hi
  have f := fits (κ := κ) (buf := "Dg") h hi (by decide)
  have sel := Runs.sel (s := Sweep.writes s "Dg" i y) f
    (fits (buf := "H") h hi (by decide)) (local_fits (b := "H") (by decide)) f
  simp only [Stripes.set,Stripes.get,atCell] at sel
  change Runs _ _ _ _ _ _ (put _ "Dg" i (if Sweep.writes s "Dg" i y "H" i = 0 then
    Sweep.writes s "Dg" i y "Dg" i else Sweep.writes s "Dg" i y "H" 0)) at sel
  simp only [Has,zero_add] at dir carry
  have hz : s "H" 0 = 0 := by
    rw [dir 0 (Nat.two_pow_pos _),BitPlanes.plane]
    exact (mask_zero _ _ _).mpr (Nat.zero_testBit _)
  rw [← Sweep.writes_succ]
  rw [Sweep.writes_current,Sweep.writes_current,Sweep.writes_other _ (by decide),
    dir i hi,carry i hi,hz,BitPlanes.plane] at sel
  simp only [mask_zero] at sel
  cases ht : i.testBit d <;> simpa [y,ht,BitPlanes.mask] using sel

private structure Progress (s t : Bank D) (R μ : ℕ) (x : Mem D) (j : ℕ) : Prop where
  frame : Preserves s t changes
  borrow : Has (t "Dg") 0 (2^R) (BitPlanes.mask D (streamTurn (2^R) μ x j).1)
  data : Has (t "X") 0 (2^R) (streamTurn (2^R) μ x j).2

private theorem advance (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (hj : j < z+2+1)
    (cur : Progress s t R (z+2+a) x j) :
    ∃ u, Runs D κ p (bindVar e "level" j) round t u ∧
      Progress s u R (z+2+a) x (j+1) := by
  let μ := z+2+a
  let c := (streamTurn (2^R) μ x j).1
  have ht : t "U" 0 = 1 := by rw [cur.frame _ (by decide),hu]
  have hd : μ+2+j < R := by have := room_bits h hc; unfold μ; omega
  have hb := h.bind "level" j
  obtain ⟨w,rw',fw,dir,out⟩ := stage_run (κ := κ) (b := rowBit "level") .route c hb alloc
    (by simp [rowBit,column,beta,Size.eval,bindVar,hc.index,hc.parity,μ])
    (by intros; simp [rowBit,column,beta,Size.eval,bindVar,hc.index,hc.parity,μ])
    hd ht cur.data (fun _ => cur.borrow) (fun hn => False.elim (hn rfl))
  have carry : Has (w "Dg") 0 (2^R) (BitPlanes.mask D c) := by
    rw [fw _ (by decide)]
    exact cur.borrow
  obtain ⟨u,ru,fu,next⟩ := clear_run (κ := κ) hb dir carry
  refine ⟨u,.cons rw' (.cons ru .nil),
    cur.frame.again ((fw.chain fu).more (by simp [stageChanges,changes])),?_,?_⟩
  · intro i hi
    rw [next i hi]
    simp only [streamTurn,BitPlanes.mask,tab_at _ _ hi,c,μ]
  · rw [fu _ (by decide)]
    exact out

theorem rotate_run (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e rotate s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) (FlatFold.turn (z+2+a) (z+2+1)) x) := by
  obtain ⟨w,rw',fw⟩ := BitPlanes.run (κ := κ) (dst := "Dg") (len := "F")
    (bit := column) (d := z+2+a) h.k hu h.f h.space (h.toRoom.fits (by decide))
    (by decide) (by decide) (by intros; simp [column,beta,Size.eval,bindVar,hc.index,hc.parity])
  have init : Progress s w R (z+2+a) x 0 := by
    refine ⟨fw.frame.more (by simp [changes]),?_,?_⟩
    · intro i hi
      rw [fw.data i hi]
      simp only [BitPlanes.plane,BitPlanes.mask,streamTurn,tab_at _ _ hi]
    · rw [fw.frame _ (by decide)]
      exact input
  obtain ⟨t,rt,ok⟩ := Runs.loop_inv (I := fun j t => Progress s t R (z+2+a) x j)
    (rows_eval hc κ) init (fun _ hj _ cur => advance h hc alloc hu hj cur)
  refine ⟨t,.cons rw' (.cons rt .nil),ok.frame,?_⟩
  rw [← (FlatFold.streamTurn_eq _ _ _ _).2]
  exact ok.data

theorem scale_run (h : Bounds D p e r R v) (hc : Choice e v z a)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e scale s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.normalize D (2^R) x (z+2+1)) := by
  refine Runs.loop_inv (I := fun j t => Preserves s t changes ∧
    Has (t "X") 0 (2^R) (FlatFold.normalize D (2^R) x j)) (rows_eval hc κ)
      ⟨fun _ _ => rfl,input⟩ ?_
  rintro j _ t ⟨fr,hx⟩
  have run := Sweep.scan_run (κ := κ) (s := t) (z := "X") (.half "X")
    (h.toRoom.bind "level" j) (by decide) (by decide) (by decide)
  refine ⟨_,run,fr.again ((Sweep.writes_frame _ _).more (by simp [changes])),?_⟩
  intro i hi
  have old := hx i hi
  rw [zero_add] at old
  rw [zero_add,Sweep.writes_before _ hi,Sweep.LaneOp.val,old,FlatFold.normalize,tab_at _ _ hi]

private theorem pair_run (op : BitStage.Mode) (hop : op ≠ .route)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ev : b.eval κ e = d) (stable : ∀ i < 2^R, b.eval κ (bindVar e "c" i) = d)
    (hd : d < R) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (stage op b) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) [FlatFold.pair op d] x) := by
  obtain ⟨t,rt,ft,_,out⟩ := stage_run op (fun _ => true) h alloc ev stable hd hu input
    (fun he => False.elim (hop he)) (fun _ _ => rfl)
  exact ⟨t,rt,ft.more (by simp [stageChanges,changes]),out⟩

/-- Every lane of X agrees with the total folded memory, with no
assumption on the number of parents or on the initial scratch banks. -/
theorem runs (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (input : Has (s "X") 0 (2^R) x)
    (g : FlatTree.Shape) (hg : g.e = Sweep.degree z a) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.folded D R g x) := by
  have last := room_bits h hc
  have unit {t : Bank D} (fr : Preserves s t changes) : t "U" 0 = 1 := by
    rw [fr _ (by decide),hu]
  obtain ⟨u,ru,fu,xu⟩ := pair_run (κ := κ) (b := column + 1) (d := z+2+a+1)
    .minus (by simp) h alloc (by simp [column,beta,Size.eval,hc.index,hc.parity])
    (by intros; simp [column,beta,Size.eval,bindVar,hc.index,hc.parity]) (by omega) hu input
  obtain ⟨w,rw',fw,xw⟩ := rotate_run (κ := κ) h hc alloc (unit fu) xu
  have fr := fu.again fw
  obtain ⟨y,ry,fy,xy⟩ := pair_run (κ := κ) (b := column) (d := z+2+a)
    .plus (by simp) h alloc (by simp [column,beta,Size.eval,hc.index,hc.parity])
    (by intros; simp [column,beta,Size.eval,bindVar,hc.index,hc.parity]) (by omega) (unit fr) xw
  have fr' := fr.again fy
  obtain ⟨q,rq,fq,xq⟩ := pair_run (κ := κ) (b := rowBit beta)
    .minus (by simp) h alloc (by simp [rowBit,column,beta,Size.eval,hc.index,hc.parity])
    (by intros; simp [rowBit,column,beta,Size.eval,bindVar,hc.index,hc.parity]) last (unit fr') xy
  obtain ⟨t,rt,ft,xt⟩ := scale_run (κ := κ) h hc xq
  refine ⟨t,.cons ru (.cons rw' (.cons ry (.cons rq (.cons rt .nil)))),
    (fr'.again fq).again ft,?_⟩
  have ha := hc.lta
  unfold Sweep.degree at hg
  have hl : g.p.l = z+2 := by change g.e/2 = _; omega
  have hm : FlatFold.mu g = z+2+a := by unfold FlatFold.mu; omega
  simp only [FlatFold.folded,hm,hl,FlatFold.stages,FlatFold.joinOps,FlatFold.sweep_append]
  exact xt

/-! ## Standalone layout and circuit work -/

namespace Cost

def program (S z a : ℕ) : Implementation where
  name := "Inverse grid fold"
  sizes := [("K",width S), ("F",Sweep.total S), ("e",BitPlanes.Cost.exponent S),
    ("lgF",Sweep.addrBits S), ("choices",Sweep.bound S), ("split",.const z), ("parity",.const a)]
  buffers := ("U" :: changes).map fun w => ⟨w,3*"F","K"⟩
  algorithms := [⟨"Fold",["X","U"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

-- As in ShiftScan, the validity and work expansion proofs are
-- reflexivity terms. The kernel reduces the circuit definitions.
theorem valid (S z a : ℕ) : (program S z a).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem standalone {S : ℕ} (hS : 0 < S) (hz : z < Sweep.splits S κ) (ha : a < 2)
    {s : Bank (dims S κ)} {x : Mem (dims S κ)} (hu : s "U" 0 = 1)
    (input : Has (s "X") 0 (Sweep.L S κ) x)
    (g : FlatTree.Shape) (hg : g.e = Sweep.degree z a) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S z a).sizeEnv κ) node s t ∧
      Preserves s t changes ∧
      Has (t "X") 0 (Sweep.L S κ) (FlatFold.folded (dims S κ) (Sweep.R S κ) g x) := by
  have h : Bounds (dims S κ) (Sweep.arena S κ) ((program S z a).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) :=
    Bounds.of_dims hS rfl rfl rfl rfl rfl
  exact runs h ⟨rfl,rfl,hz,ha⟩ (Sweep.span_arena S κ).symm.le hu input g hg

/-- Three local banks at the standard arena capacity, excluding U and X. -/
def scratchBits (S z a κ : ℕ) :=
  let g := program S z a
  ((g.buffers.filter (fun w => w.name != "U" && w.name != "X")).map fun w =>
    w.length.eval κ (g.sizeEnv κ) * w.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S z a κ : ℕ) :
    scratchBits S z a κ = 9 * Sweep.L S κ * (dims S κ).K := by
  let n := 3 * Sweep.L S κ * (dims S κ).K
  change n+(n+(n+0)) = _
  unfold n
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def expanded (K F z a : Size) : Size :=
  let l := z+2
  let m := l+a
  let n := l+1
  let select := K+K+K+K
  let ar := K+(K+K+K)
  let pick := F*(select+moves K 4)
  let math := F*(ar+moves K 3)
  let clear := F*(select+moves K 3)
  let step := fun d last => BitPlanes.Cost.expanded K F d + ((F*K + pick) + last)
  let glue := 1+(3*F)*K+(3*F)*K
  let turn := n*((step (m+2+n) pick + clear) + glue)
  let rot := BitPlanes.Cost.expanded K F m + turn
  let scaleCost := n*(math+1)
  step (m+1) math + (rot + (step m math + (step (m+2+l) math + scaleCost)))

/-- The outer loop pays for both nonlinear offsets at full buffer length. -/
theorem work_expanded (S z a : ℕ) :
    node.work (program S z a) = expanded (width S) (Sweep.total S) (.const z) (.const a) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

/-- Here l is the block exponent beta and m is the column exponent mu. -/
def cost (K F l m : ℕ) :=
  16*K + F*(105*K+20+8*m+2*l) + (l+1)*(4*K+2+F*(60*K+10+2*m+2*(l+1)))

theorem exact_work (S z a κ : ℕ) :
    (node.work (program S z a)).evalK κ =
      cost (dims S κ).K (Sweep.L S κ) (z+2) (z+2+a) := by
  rw [work_expanded]
  suffices ∀ K F l m : Size, (expanded K F l m).evalK κ =
      cost (K.evalK κ) (F.evalK κ) (l.evalK κ+2) (l.evalK κ+2+m.evalK κ) from
    this (width S) (Sweep.total S) (.const z) (.const a)
  intro K F l m
  simp only [expanded,moves,BitPlanes.Cost.expanded,cost,Size.evalK,Size.eval]
  ring

/-- Uniform even at the one-past-the-end values substituted by the
circuit work model for enclosing split and parity loop indices. -/
theorem work_bounds (S κ : ℕ) (hz : z ≤ Sweep.splits S κ) (ha : a ≤ 2) :
    let n := z+2+1
    let M := Sweep.L S κ * (dims S κ).K
    (105+60*n)*M ≤ (node.work (program S z a)).evalK κ ∧
    (node.work (program S z a)).evalK κ ≤ (123+66*n)*M := by
  rw [exact_work]
  let F := Sweep.L S κ
  let K := (dims S κ).K
  let l := z+2
  let m := l+a
  have hk : 4*(2*Sweep.splits S κ+6)+6+1 < K := Sweep.signed_room S κ
  have hf : 1 ≤ F := Nat.two_pow_pos _
  have base : 16*K+F*(105*K+20+8*m+2*l) ≤ F*(123*K) := by
    have h₀ := Nat.mul_le_mul_right (16*K) hf
    have h₁ := Nat.mul_le_mul_left F (show 16*K+(105*K+20+8*m+2*l) ≤ 123*K by
      unfold m l; omega)
    rw [Nat.mul_add] at h₁
    omega
  have step : 4*K+2+F*(60*K+10+2*m+2*(l+1)) ≤ F*(66*K) := by
    have h₀ := Nat.mul_le_mul_right (4*K+2) hf
    have h₁ := Nat.mul_le_mul_left F (show 4*K+2+(60*K+10+2*m+2*(l+1)) ≤ 66*K by
      unfold m l; omega)
    rw [Nat.mul_add] at h₁
    omega
  change (105+60*(l+1))*(F*K) ≤ cost K F l m ∧ cost K F l m ≤ (123+66*(l+1))*(F*K)
  unfold cost
  constructor
  · rw [show (105+60*(l+1))*(F*K) = F*(105*K)+(l+1)*(F*(60*K)) by ring]
    apply Nat.add_le_add
    · exact (Nat.mul_le_mul_left F (by omega)).trans (Nat.le_add_left _ _)
    · exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left F (by omega)).trans (Nat.le_add_left _ _))
  · exact (Nat.add_le_add base (Nat.mul_le_mul_left _ step)).trans_eq (by ring)

def budget (S : ℕ) : Size :=
  (123+66*(Sweep.bound S+3)) * (Sweep.total S * width S)

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,4⟩ := by
  have fac : IsTheta (123+66*(Sweep.bound S+3) : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.bound
    generalize addr S = k
    cases k <;> apply Size.order_sound <;> rfl
  exact fac.mul (Sweep.memory_order S)

theorem work_budget (S κ : ℕ) (hz : z ≤ Sweep.splits S κ) (ha : a ≤ 2) :
    (node.work (program S z a)).evalK κ ≤ (budget S).evalK κ :=
  (work_bounds S κ hz ha).2.trans (Nat.mul_le_mul_right _
    (show 123+66*(z+2+1) ≤ 123+66*(Sweep.splits S κ+3) by omega))

/-- The largest legal split already attains the budget order. -/
theorem largest_order (S : ℕ) (ha : a < 2) :
    IsTheta (fun κ => (node.work (program S (Sweep.splits S κ-1) a)).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hk
  obtain ⟨upper,lower⟩ := h κ hk
  have hz : Sweep.splits S κ-1 ≤ Sweep.splits S κ := Nat.sub_le _ _
  constructor
  · exact (work_budget S κ hz ha.le).trans (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (work_bounds S κ hz ha.le).1)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show 123+66*(Sweep.splits S κ+3) ≤
      2*(105+60*(Sweep.splits S κ-1+2+1)) by omega)

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FoldScan
