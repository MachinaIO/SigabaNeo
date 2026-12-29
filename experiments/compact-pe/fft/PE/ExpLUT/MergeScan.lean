import PE.ExpLUT.FFTAttempt
import PE.ExpLUT.FlatPass
import PE.ExpLUT.ShiftScan

/-!
# Merge rounds over the full FFT allocation

Shift X into Y by the butterfly distance. One address plane controls
both broadcasts. Read X ahead in place, then rotate the odd broadcast
and add back the even broadcast. Only the selected stream needs a
valid input coefficient.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.MergeScan

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Room scanTo)
open RotatePlanes (Plane)
open CoeffFFT (tab_at)

variable {D : Dims} {κ r R v z a k w i : ℕ} {p : Plan} {e : Env} {s : Bank D}
  {x y : Mem D} {c : Plane}

def changes := ["X","Y","B","H","Dg","direct","wrap","digitBit","L","R"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,localNames]

def broadcast (F w k : ℕ) (b : Bool) (x : Mem D) :=
  FlatPass.rowMove F w (FlatFFT.broadcast k b) x

theorem broadcast_at (b : Bool) (x : Mem D) (hi : i < 2^R) :
    broadcast (2^R) w k b x i =
      if i.testBit (k+w) ^^ b then x (i ^^^ 2^(k+w)) else x i := by
  rw [broadcast, FlatPass.rowMove, FlatPass.broadcast_plane, FlatPass.switch, tab_at _ _ hi]
  rfl

theorem merge_at (c : Plane) (x y : Mem D) (hi : i < 2^R) :
    (FlatPass.exec (FlatPass.merge (2^R) w k) ((c,x),y)).1.2 i =
      broadcast (2^R) w k false x i +
      (RotatePlanes.stream w (2^R) (w-(k+1)) 0 false 0
        (broadcast (2^R) w k true x) (k+1)).2 i := by
  rw [FlatPass.merge, FlatPass.exec_append, FlatPass.exec_append, FlatPass.turns_eq]
  exact tab_at 0 (fun j => broadcast (2^R) w k false x j +
    (RotatePlanes.stream w (2^R) (w-(k+1)) 0 false 0
      (broadcast (2^R) w k true x) (k+1)).2 j) hi

private theorem plane_zero (D : Dims) (d i : ℕ) :
    BitPlanes.plane D d i = 0 ↔ i.testBit d = false := by
  constructor
  · intro hz
    have h := BitPlanes.canonical D (fun j => j.testBit d) i
    unfold BitPlanes.plane at hz
    rw [hz, ZMod.val_zero] at h
    cases he : i.testBit d <;> simp_all
  · intro hz
    simp [BitPlanes.plane,BitPlanes.mask,hz]

/-- A single direction bit chooses both sides. The discarded word can
lie outside the logical array in either shifted window. -/
theorem select_pair {b u l : ZMod D.q} (hd : k+w < R) (hi : i < 2^R)
    (hb : b = BitPlanes.plane D (k+w) i)
    (hx : Has (s "X") 0 (2^R) x)
    (hu : u = s "X" (2^(k+w)+i))
    (hl : ∀ j < 2^R, 2^(k+w)+j = i → l = s "X" j) :
    (if b = 0 then s "X" i else l) = broadcast (2^R) w k false x i ∧
    (if b = 0 then u else s "X" i) = broadcast (2^R) w k true x i := by
  simp only [Has,zero_add] at hx
  simp only [hb, plane_zero, broadcast_at _ _ hi]
  have hj := BitStage.flip_lt hd hi
  cases he : i.testBit (k+w) with
  | false =>
    rw [BitStage.flip_up he, Nat.add_comm i] at hj ⊢
    simp [hu,hx _ hi,hx _ hj]
  | true =>
    simp [hl _ hj (BitStage.flip_down he),hx _ hi,hx _ hj]

/-- Both broadcasts fit in one left-to-right loop. At cell j the
current and forward X inputs still belong to the untouched suffix. -/
private theorem selects_run (alloc : 2^R ≤ span p) (len : e "F" = 2^R)
    (hd : k+w < R) (val : index.eval κ e = k+w)
    (plane : Has (s "H") 0 (2^R) (BitPlanes.plane D (k+w)))
    (input : Has (s "X") 0 (2^R) x)
    (shift : ∀ j < 2^R, s "Y" (2^(k+w)+j) = s "X" j) :
    ∃ t, Runs D κ p e selects s t ∧ Preserves s t ["Y","X"] ∧
      Has (t "Y") 0 (2^R) (broadcast (2^R) w k false x) ∧
      Has (t "X") 0 (2^R) (broadcast (2^R) w k true x) := by
  let even := broadcast (2^R) w k false x
  let odd := broadcast (2^R) w k true x
  let I := fun i (t : Bank D) => Preserves s t ["Y","X"] ∧
    (∀ j, t "Y" j = if j < i then even j else s "Y" j) ∧
    (∀ j, t "X" j = if j < i then odd j else s "X" j)
  have run : ∃ t, Runs D κ p e selects s t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) len ⟨fun _ _ => rfl,by simp,by simp⟩ ?_
    rintro i hi t ⟨fr,ty,tx⟩
    let env := bindVar e "c" i
    have idx (b : String) : (cell b).idx.eval κ env = i := by
      simp [cell,Index.eval,Size.eval,env,bindVar]
    have off : offset.eval κ env = 2^(k+w) := by rw [offset,Size.eval,← val]; rfl
    have ahead : (cell "X" "c" offset).idx.eval κ env = 2^(k+w)+i := by
      simp only [cell,Index.eval,off]
      simp [env,Size.eval,bindVar]
    have fit {b : String} (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      unfold FitsRef
      rw [idx]
      exact ⟨by change i+1 ≤ cap D p b; rw [cap_local hb]; omega,by decide⟩
    have fx := fit (b := "X") (by decide)
    have fy := fit (b := "Y") (by decide)
    have fh := fit (b := "H") (by decide)
    have fu : FitsRef D κ p env (cell "X" "c" offset) := by
      have dist : 2^(k+w) < 2^R := Nat.pow_lt_pow_right (by decide) hd
      unfold FitsRef
      rw [ahead]
      exact ⟨show 2^(k+w)+i+1 ≤ 3*span p by omega,by decide⟩
    obtain ⟨ey,ex⟩ := select_pair (b := s "H" i) (u := s "X" (2^(k+w)+i)) (l := s "Y" i)
      hd hi (by simpa using plane i hi) input rfl (by rintro j hj rfl; exact shift j hj)
    have ry : Runs D κ p env (.select (cell "Y") (cell "H") (cell "Y") (cell "X"))
        t (put t "Y" i (even i)) := by
      have r := Runs.sel (s := t) fy fh fy fx
      rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,idx,idx,idx] at r
      change Runs _ _ _ _ _ _ (put _ "Y" i (if t "H" i = 0 then t "X" i else t "Y" i)) at r
      simpa only [fr "H" (by decide),tx,ty,ite_eq_right (Nat.lt_irrefl i),ey] using r
    let a := put t "Y" i (even i)
    have rx : Runs D κ p env (.select (cell "X") (cell "H") (cell "X") (cell "X" "c" offset))
        a (put a "X" i (odd i)) := by
      have r := Runs.sel (s := a) fx fh fx fu
      rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,idx,idx,ahead] at r
      change Runs _ _ _ _ _ _ (put _ "X" i (if a "H" i = 0 then a "X" (2^(k+w)+i)
        else a "X" i)) at r
      have ax : a "X" = t "X" := Function.update_of_ne (by decide) _ _
      have ah : a "H" = t "H" := Function.update_of_ne (by decide) _ _
      simpa only [ax,ah,fr "H" (by decide),tx,ite_eq_right (Nat.lt_irrefl i),
        ite_eq_right (show ¬ 2^(k+w)+i < i by omega),ex] using r
    refine ⟨_,.cons ry (.cons rx .nil),?_,?_,?_⟩
    · intro b hb
      have eq := fr b hb
      simp at hb
      simp [a,put,hb,eq]
    · intro j
      by_cases h : j = i
      · subst j; simp [a,put]
      · simp [a,put,h,ty,show j < i+1 ↔ j < i by omega]
    · intro j
      by_cases h : j = i
      · subst j; simp [a,put]
      · simp [a,put,h,tx,show j < i+1 ↔ j < i by omega]
  obtain ⟨t,rt,fr,ty,tx⟩ := run
  exact ⟨t,rt,fr,fun i hi => by rw [zero_add,ty,ite_eq_left hi],
    fun i hi => by rw [zero_add,tx,ite_eq_left hi]⟩

theorem pair_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (hd : k+w < R) (val : index.eval κ e = k+w)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e pair s t ∧ Preserves s t ["B","H","Y","X"] ∧
      Has (t "Y") 0 (2^R) (broadcast (2^R) w k false x) ∧
      Has (t "X") 0 (2^R) (broadcast (2^R) w k true x) := by
  have stable (j : ℕ) (_ : j < 2^R) : index.eval κ (bindVar e "c" j) = k+w := by
    rw [← val]
    rfl
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (len := "F") room.k hu room.f small
    (room.fits (by decide)) (by decide) (by decide) stable
  have dist : 2^(k+w) < 2^R := Nat.pow_lt_pow_right (by decide) hd
  have off : offset.eval κ e = 2^(k+w) := by rw [offset,Size.eval,val]
  have near : 0 + 2^R ≤ 3 * span p := by omega
  have far : offset.eval κ e + 0 + 2^R ≤ 3 * span p := by omega
  have fx : FitsRef D κ p e (ptr "X") (2^R) := ⟨near,Nat.two_pow_pos _⟩
  have fy : FitsRef D κ p e (ptr "Y" offset) (2^R) := ⟨far,Nat.two_pow_pos _⟩
  let b := writeRange a "Y" (2^(k+w)) (2^R) (a "X")
  have rb : Runs D κ p e (.copy (ptr "Y" offset) (ptr "X") "F") a b := by
    simpa [b,ptr,Index.eval,off] using Runs.copy (s := a) (sz := "F") room.f fy fx
  have fb : Preserves a b ["Y"] := fun _ h => Function.update_of_ne (by simpa using h) _ _
  have ctrl : Has (b "H") 0 (2^R) (BitPlanes.plane D (k+w)) := by
    rw [fb "H" (by decide)]
    exact ha.data
  have data : Has (b "X") 0 (2^R) x := by
    rw [fb "X" (by decide),ha.frame "X" (by decide)]
    exact input
  obtain ⟨t,rt,ft,even,odd⟩ := selects_run alloc room.f hd val ctrl data
    (by intro j hj; simp [b,writeRange,hj])
  exact ⟨_,.cons ra (.cons rb (.cons rt .nil)),((ha.frame.chain fb).chain ft).more (by simp),
    even,odd⟩

/-- One butterfly level. The input carry and partner values are arbitrary
because the first twiddle tick resets the carry and pair overwrites Y. -/
theorem round_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (hd : k+w < R) (hw : k+1 ≤ w)
    (level : e "level" = k) (width : W.eval κ e = w)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e round s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPass.exec (FlatPass.merge (2^R) w k) ((c,x),y)).1.2 := by
  have val : index.eval κ e = k+w := congrArg₂ Nat.add level width
  obtain ⟨a,ra,fa,even,odd⟩ := pair_run room alloc small hd val hu input
  have ready : ShiftScan.Ready D κ p e W height R w (k+1) :=
    ⟨room,alloc,small,width,fun _ _ _ _ => congrArg (· + 1) level,hw,by omega⟩
  obtain ⟨b,rb,out⟩ := ShiftScan.runs ready (by rw [fa "U" (by decide),hu]) odd
  have rt := Sweep.scan_run (κ := κ) (s := b) (z := "X") (.add "Y" "X") room
    (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  refine ⟨_,.cons ra (.cons rb (.cons rt .nil)),?_,?_⟩
  · exact ((fa.chain out.frame).chain (Sweep.writes_frame _ _)).more
      (by simp [ShiftScan.changes,changes])
  · intro j hj
    rw [merge_at c x y hj,zero_add,Sweep.writes_before _ hj,Sweep.LaneOp.val,
      out.frame "Y" (by decide)]
    simpa only [zero_add] using congrArg₂ (· + ·) (even j hj) (out.out j hj)

/-- Each iteration consumes the full X prefix from its predecessor. The
parent and row count need no special treatment, even on an inactive tier. -/
theorem runs (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec ((List.range (z+2+1)).flatMap (FlatPass.merge (2^R) (z+2+a+2)))
          ((c,x),y)).1.2 := by
  let w := z+2+a+2
  let n := z+2+1
  let state := fun j => FlatPass.exec ((List.range j).flatMap (FlatPass.merge (2^R) w)) ((c,x),y)
  let I := fun j (u : Bank D) => Preserves s u changes ∧ Has (u "X") 0 (2^R) (state j).1.2
  have len : levels.eval κ e = n := by simp [levels,Size.eval,hc.index,n]
  have fit : n+w ≤ R := by
    have := h.spare
    have := hc.ltz
    have := hc.lta
    unfold w n
    omega
  refine Runs.loop_inv (I := I) len ⟨fun _ _ => rfl,input⟩ ?_
  rintro j hj t ⟨fr,cur⟩
  have width : W.eval κ (bindVar e "level" j) = w := by
    simp [W,Size.eval,bindVar,hc.index,hc.parity,w]
  obtain ⟨u,ru,fu,data⟩ := round_run (k := j) (h.toRoom.bind "level" j) alloc h.space
    (by omega) (by unfold n w at *; omega) (by simp [bindVar]) width
    (by rw [fr "U" (by decide),hu]) cur (state j).1.1 (state j).2
  refine ⟨u,ru,fr.again fu,?_⟩
  have step : state (j+1) = FlatPass.exec (FlatPass.merge (2^R) w j) (state j) := by
    simp [state,List.range_succ,List.flatMap_append,FlatPass.exec_append]
  rw [step]
  exact data

/-! ## Work on the FFTShape arena -/

namespace Cost

def program (S z a : ℕ) : Implementation where
  name := "All butterfly merges"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("e",CoeffFFT.Budget.logLength S + .clog2 (.add ell 1)),("choices",Sweep.bound S),
    ("split",.const z),("parity",.const a)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Merge",["X","U"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S z a : ℕ) : (program S z a).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready (S κ : ℕ) (hs : 0 < S) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    let e := (program S z a).sizeEnv κ
    Sweep.Bounds (dims S κ) (Sweep.arena S κ) e (ringExp S κ) (Sweep.R S κ)
      (Sweep.splits S κ) ∧ Sweep.Choice e (Sweep.splits S κ) z a ∧
      Sweep.L S κ ≤ span (Sweep.arena S κ) :=
  ⟨Sweep.Bounds.of_dims hs rfl rfl rfl rfl rfl,⟨rfl,rfl,hz,ha⟩,(Sweep.span_arena S κ).symm.le⟩

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def pairCost (F K d : Size) :=
  let choose := K+K+K+K
  BitPlanes.Cost.expanded K F d + (F*K + F*((choose+choose)+moves K 8))

/-- Two shifted windows and two marker references depend nonlinearly
on the outer loop index in the cost model. Charge each a full bank. -/
def expanded (F K n w : Size) :=
  let shift := ShiftScan.Cost.initial F K + w * ShiftScan.Cost.perBit F K w (n+1)
  let plus := F*((K+(K+K+K))+moves K 3)
  let full := (3*F)*K
  let glue := 1+full+full+full+full
  n*((pairCost F K (n+w) + (shift + plus)) + glue)

theorem work_expanded (S z a : ℕ) :
    node.work (program S z a) =
      expanded (Sweep.total S) (width S) (.const z + 2 + 1) (.const z + 2 + .const a + 2) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem shift_eval (S z a κ : ℕ) :
    let F := Sweep.total S
    let K := width S
    let w := Size.const z + 2 + .const a + 2
    let n := Size.const z + 2 + 1
    (ShiftScan.Cost.initial F K + w * ShiftScan.Cost.perBit F K w (n+1)).evalK κ =
      F.evalK κ*(15*K.evalK κ+2) + w.evalK κ*(12*K.evalK κ+1+F.evalK κ*
        (116*K.evalK κ+10+4*w.evalK κ+2*(n.evalK κ+1))) := by
  have h := ShiftScan.Cost.exact_work S (z+2+a+2) (z+2+1+1) κ
  rw [ShiftScan.Cost.work_expanded] at h
  exact h

/-- Exact checker work. Within each loop the public digit arguments
are evaluated at the loop bound, as required by Node.work. -/
def cost (F K n w : ℕ) :=
  n*(4*K+1 + F*(71*K+6+2*(n+w)) + w*(12*K+1+F*(116*K+10+4*w+2*(n+1))))

private theorem eval_eq (F K n w : Size) (κ : ℕ)
    (h : (ShiftScan.Cost.initial F K + w * ShiftScan.Cost.perBit F K w (n+1)).evalK κ =
      F.evalK κ*(15*K.evalK κ+2) + w.evalK κ*(12*K.evalK κ+1+F.evalK κ*
        (116*K.evalK κ+10+4*w.evalK κ+2*(n.evalK κ+1)))) :
    (expanded F K n w).evalK κ = cost (F.evalK κ) (K.evalK κ) (n.evalK κ) (w.evalK κ) := by
  simp only [Size.evalK,Size.eval] at h
  simp only [expanded,pairCost,BitPlanes.Cost.expanded,moves,cost,Size.evalK,Size.eval,h]
  ring

theorem exact_work (S z a κ : ℕ) :
    (node.work (program S z a)).evalK κ =
      cost (Sweep.L S κ) (dims S κ).K (z+2+1) (z+2+a+2) := by
  rw [work_expanded]
  exact eval_eq _ _ _ _ _ (shift_eval S z a κ)

theorem cost_bounds {F K n w : ℕ} (hf : 1 ≤ F) (hk : 4*R+6+1 < K) (hn : n+1 ≤ w)
    (hw : n+w ≤ R) :
    n*(w*(F*K)) ≤ cost F K n w ∧ cost F K n w ≤ n*((77+130*w)*(F*K)) := by
  unfold cost
  constructor
  · have h : F*K ≤ F*(116*K+10+4*w+2*(n+1)) :=
      Nat.mul_le_mul_left F (by omega)
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (h.trans
      (Nat.le_add_left _ _))).trans (Nat.le_add_left _ _))
  · apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.mul_assoc 130,Nat.mul_left_comm 77,
      Nat.mul_left_comm 130 w,Nat.mul_left_comm 130 F]
    apply Nat.add_le_add
    · have h := Nat.mul_le_mul_left F (show 4*K+1+(71*K+6+2*(n+w)) ≤ 77*K by omega)
      rw [Nat.mul_add] at h
      exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hf) _).trans h
    · have h := Nat.mul_le_mul_left F (show 12*K+1+(116*K+10+4*w+2*(n+1)) ≤ 130*K by omega)
      rw [Nat.mul_add] at h
      exact Nat.mul_le_mul_left _ ((Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hf) _).trans h)

/-- A uniform bound for every split and both parities. -/
def budget (S : ℕ) : Size :=
  (Sweep.bound S+2)*((77+130*(Sweep.bound S+4))*(Sweep.total S*width S))

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,5⟩ := by
  have hn : IsTheta (Sweep.bound S+2 : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.bound
    generalize addr S = j
    cases j <;> apply Size.order_sound <;> rfl
  have hw : IsTheta (77+130*(Sweep.bound S+4) : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.bound
    generalize addr S = j
    cases j <;> apply Size.order_sound <;> rfl
  exact hn.mul (hw.mul (Sweep.memory_order S))

theorem work_budget (S κ : ℕ) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    (node.work (program S z a)).evalK κ ≤ (budget S).evalK κ := by
  rw [exact_work]
  have bound := cost_bounds (F := Sweep.L S κ) (n := z+2+1) (w := z+2+a+2)
    (Nat.two_pow_pos _) (Sweep.signed_room S κ) (by omega) (by unfold Sweep.R; omega)
  change _ ≤ (Sweep.splits S κ+2)*((77+130*(Sweep.splits S κ+4))*(Sweep.L S κ*(dims S κ).K))
  exact bound.2.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))

/-- The final candidate with odd parity attains the order of the envelope. -/
theorem full_order (S : ℕ) :
    IsTheta (fun κ => (node.work (program S (Sweep.splits S κ-1) 1)).evalK κ) ⟨3,5⟩ := by
  obtain ⟨C,k,hC,h⟩ := budget_order S
  refine ⟨C*207,k,by omega,fun κ hk => ?_⟩
  have hz : Sweep.splits S κ-1 < Sweep.splits S κ := by unfold Sweep.splits; omega
  obtain ⟨upper,lower⟩ := h κ hk
  constructor
  · exact (work_budget S κ hz (by decide : 1 < 2)).trans
      (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc C]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [exact_work]
    let n := Sweep.splits S κ + 2
    let w := Sweep.splits S κ + 4
    have bound := cost_bounds (F := Sweep.L S κ) (n := n) (w := w)
      (Nat.two_pow_pos _) (Sweep.signed_room S κ) (by unfold n w; omega)
      (by unfold n w Sweep.R; omega)
    rw [show Sweep.splits S κ-1+2+1 = n by unfold n; omega,
      show n+2 = w by rfl]
    refine le_trans ?_ (Nat.mul_le_mul_left 207 bound.1)
    change n*((77+130*w)*(Sweep.L S κ*(dims S κ).K)) ≤ _
    rw [mul_left_comm 207, ← mul_assoc 207]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold w; omega))

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.MergeScan
