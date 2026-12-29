import PE.ExpLUT.FFTColumn

/-!
# A single ascending sweep for the inverse

Drop the leaf descriptor, mark the end of the stack with one, and discard
the repeated threes using scalar operations. The remaining parent exponents
are strictly increasing in pop order. At each candidate a single difference
controls both a conditional pop and the commit of the staged inverse.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.OrderedBack
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree Sweep

variable {D : Dims} {κ r R v i j n z a m : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x y final : Mem D} {op : Node}

/-- With i parents left, their indices run from i-1 down to zero. -/
def parent (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (tier r 5 i).e

structure Pending (r i : ℕ) (s : Bank D) : Prop where
  size : i ≤ r
  stack : ∀ j ≤ i, s "spread" j = (parent r (i-j) : ℕ)

theorem Pending.same (hs : Pending r i s) (eq : t "spread" = s "spread") :
    Pending r i t :=
  ⟨hs.size,fun j hj => by rw [eq]; exact hs.stack j hj⟩

theorem parent_le (hr : 3 ≤ r) (i : ℕ) : parent r i ≤ r := by
  cases i with
  | zero => rw [parent]; omega
  | succ k => exact (fixed hr 5 k).2

theorem parent_three (hr : 3 ≤ r) (i : ℕ) : parent r i = 3 ↔ depth r < i := by
  cases i with
  | zero => simp [parent]
  | succ k =>
    rw [parent]
    exact ⟨fun h => Nat.lt_succ_of_le ((stopped _ _ _).mp h.le),
      fun h => end_exp hr _ (Nat.le_of_lt_succ h)⟩

theorem parent_strict (hi : i+1 < depth r) :
    parent r (i+2) < parent r (i+1) := by
  have h := mt (stopped r 5 i).mp (show ¬depth r ≤ i by omega)
  rw [parent,parent,tier_step]
  change CoeffFFT.nextExp _ < _
  unfold CoeffFFT.nextExp
  omega

theorem shift_run (h : Bounds D p e r R v) (s : Bank D) :
    ∃ t, Runs D κ p e shift s t ∧ Preserves s t ["spread"] ∧
      ∀ j ≤ r, t "spread" j =
        if j < r ∧ s "tmp" 0 = 0 then s "spread" (j+1) else s "spread" j := by
  let w : Mem D := fun j => if s "tmp" 0 = 0 then s "spread" (j+1) else s "spread" j
  have init : Sweep.writes s "spread" 0 w = s := by simp [Sweep.writes]
  have step : Runs D κ p e shift (Sweep.writes s "spread" 0 w)
      (Sweep.writes s "spread" r w) := by
    refine Runs.loop (v := fun j => Sweep.writes s "spread" j w) (sz := "e") h.level ?_
    intro j hj
    let b := bindVar e "stackIndex" j
    let u := Sweep.writes s "spread" j w
    have space := h.length.trans (h.toRoom.fits (z := "spread") (by decide))
    have f : FitsRef D κ p b (cell "spread" "stackIndex") := by
      simp [FitsRef,b,cell,Index.eval,Size.eval,bindVar]
      omega
    have g : FitsRef D κ p b (cell "spread" "stackIndex" 1) := by
      simp [FitsRef,b,cell,Index.eval,Size.eval,bindVar]
      omega
    have ft : FitsRef D κ p b (ptr "tmp") := local_fits (by decide)
    have sel := Runs.sel (s := u) f ft f g
    have nxt : u "spread" (j+1) = s "spread" (j+1) := by
      simp [u,Sweep.writes]
    have now : u "spread" j = s "spread" j := writes_current _ _ _
    have flag : u "tmp" = s "tmp" := writes_other _ (by decide)
    rw [← writes_succ]
    simpa [b,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,bindVar,
      Nat.add_comm 1 j,flag,nxt,now,w] using sel
  rw [init] at step
  refine ⟨_,step,writes_frame _ _,?_⟩
  intro j _
  by_cases hj : j < r <;> simp [Sweep.writes,hj,w]

def consume (r i n : ℕ) := if parent r i = n then i-1 else i

theorem takeIf_run {value : Size} (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hs : Pending r i s) (hv : value.eval κ e = n) (hn : 3 ≤ n) (hq : n < D.q) :
    ∃ t, Runs D κ p e (takeIf value) s t ∧ Preserves s t ["tmp","spread"] ∧
      Pending r (consume r i n) t ∧ (t "tmp" 0 = 0 ↔ parent r i = n) := by
  let u := put s "tmp" 0 (↑n)
  let d : ZMod D.q := ↑n - ↑(parent r i)
  let b := put u "tmp" 0 d
  have head : s "spread" 0 = (parent r i : ℕ) := hs.stack 0 (Nat.zero_le i)
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have fs : FitsRef D κ p e (ptr "spread") := local_fits (by decide)
  have ra : Runs D κ p e (constant "tmp" value) s u :=
    constant_run h.k hu (by decide) (by decide) hv
  have rb : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "spread")) u b := by
    convert Runs.sub (s := u) h.k ft ft fs using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,b,u,put,d,head]
  have test : b "tmp" 0 = 0 ↔ parent r i = n := by
    simp only [b,put,Function.update_self,d,sub_eq_zero]
    constructor
    · intro eq
      have he := congrArg ZMod.val eq
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hq,
        Nat.mod_eq_of_lt ((parent_le h.first i).trans_lt h.level_small)] at he
      exact he.symm
    · intro he; rw [he]
  obtain ⟨t,rt,ft',ht⟩ := shift_run (κ := κ) h b
  have fb : Preserves s b ["tmp"] := (put_frame _ _ _ _).again (put_frame _ _ _ _)
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),fb.chain ft',?_,by rw [ft' _ (by decide),test]⟩
  have le := hs.size
  unfold consume
  split
  · rename_i he
    have pos : 0 < i := by
      by_contra! h0
      rw [show i = 0 by omega,parent] at he
      omega
    refine ⟨by omega,?_⟩
    intro j hj
    rw [ht j (by omega),ite_eq_left ⟨by omega,test.mpr he⟩,fb _ (by decide),
      hs.stack (j+1) (by omega),show i-(j+1) = i-1-j by omega]
  · rename_i he
    refine ⟨le,?_⟩
    intro j hj
    rw [ht j (by omega),ite_eq_right (fun h' => he (test.mp h'.2)),fb _ (by decide)]
    exact hs.stack j hj

/-- The unconditional pop drops the leaf slot. Its vacated capacity at r
holds the terminator, including when every descriptor equals three. -/
def prepare : Node := .seq [pop,.copy (ptr "spread" "e") (ptr "U") 1,
  .loop "trim" "e" (takeIf 3)]

theorem prepare_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hs : History r 5 r s) :
    ∃ t, Runs D κ p e prepare s t ∧ Preserves s t ["tmp","spread"] ∧
      Pending r (depth r) t := by
  have hr := h.first
  have hd := depth_bound r
  have hist : History r 5 (r-1+1) s := by rw [Nat.sub_add_cancel (by omega)]; exact hs
  obtain ⟨b,rb,sb,fb⟩ := pop_run (κ := κ) h (by omega) hist
  have fit : FitsRef D κ p e (ptr "spread" "e") := by
    change e "e" + 0 + 1 ≤ cap D p "spread" ∧ _
    rw [h.level,add_zero]
    exact ⟨h.length.trans (h.toRoom.fits (by decide)),by decide⟩
  let c := put b "spread" r 1
  have uc : b "U" 0 = 1 := by rw [fb _ (by decide),hu]
  have rc : Runs D κ p e (.copy (ptr "spread" "e") (ptr "U") 1) b c := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,Size.eval,h.level,uc,c] using
      Runs.copy_one (s := b) fit (x := ptr "U") (local_fits (by decide))
  let I (j : ℕ) (w : Bank D) :=
    Preserves s w ["tmp","spread"] ∧ Pending r (max (r-j) (depth r)) w
  have init : I 0 c := by
    refine ⟨(fb.again (put_frame _ _ _ _)).more (by simp),?_⟩
    rw [Nat.sub_zero,max_eq_left hd]
    refine ⟨le_rfl,?_⟩
    intro j hj
    by_cases eq : j = r
    · simp [c,put,eq,parent]
    · rw [show r-j = r-1-j+1 by omega,parent]
      simpa [c,put,eq] using sb j (by omega)
  have step : ∀ j < r, ∀ w, I j w →
      ∃ u, Runs D κ p (bindVar e "trim" j) (takeIf 3) w u ∧ I (j+1) u := by
    rintro j _ w ⟨fw,hw⟩
    have uw : w "U" 0 = 1 := by rw [fw _ (by decide),hu]
    obtain ⟨u,ru,fu,su,_⟩ := takeIf_run (κ := κ) (value := 3) (h.bind "trim" j)
      uw hw (n := 3) rfl le_rfl (hr.trans_lt h.level_small)
    have eq : consume r (max (r-j) (depth r)) 3 = max (r-(j+1)) (depth r) := by
      simp only [consume,parent_three hr]
      split <;> omega
    rw [eq] at su
    exact ⟨u,ru,fw.again fu,su⟩
  obtain ⟨t,rt,ft,st⟩ := Runs.loop_inv (I := I) (sz := "e") h.level init step
  exact ⟨t,.cons rb (.cons rc (.cons rt .nil)),ft,by simpa using st⟩

theorem visit_run {σ : Shape} (pays : LevelSpec D κ p r R v true op)
    (h : Bounds D p e r R v) (hc : Choice e v z a)
    (hu : s "U" 0 = 1) (hs : Pending r i s)
    (he : σ.e = degree z a) (hw : σ.child.cells ≤ FlatTree.width r)
    (hx : Saved false s σ.child.cells x) :
    ∃ t, Runs D κ p e (visit op) s t ∧ t "U" 0 = 1 ∧
      Pending r (consume r i (degree z a)) t ∧
      (parent r i = degree z a → Saved false t σ.cells (up D (FlatTree.width r) σ x)) ∧
      (parent r i ≠ degree z a → ∀ j < 2^R, t (channel false) j = s (channel false) j) := by
  have capChild : σ.child.cells ≤ 2^R := by have := h.active; omega
  have capParent : σ.cells ≤ 2^R := by rw [Shape.twice] at capChild; omega
  obtain ⟨b,rb,fb,xb⟩ := stageCopy_run (κ := κ) h s false
  have start : Has (b "X") 0 (oldCount true σ) x := by
    intro j hj
    rw [xb j (hj.trans_le capChild)]
    simpa using hx j hj
  obtain ⟨c,rc,fc,xc⟩ := pays σ x h hc he hw (fb.unit.trans hu) start
  have keep := fb.trans fc
  obtain ⟨u,ru,fu,su,test⟩ := takeIf_run h (keep.unit.trans hu) (hs.same keep.stack)
    (hc.value κ) (by unfold degree; omega) (hc.lt h)
  obtain ⟨t,rt,ft,xt⟩ := commit_run (κ := κ) h u false
  refine ⟨t,.cons rb (.cons rc (.cons ru (.cons rt .nil))),
    by rw [ft.unit,fu _ (by decide),keep.unit,hu],su.same ft.stack,?_,?_⟩
  · intro hit j hj
    rw [zero_add,xt j (hj.trans_le capParent),ite_eq_left (test.mpr hit),fu _ (by decide)]
    simpa only [zero_add,changeLevel,ite_true] using xc j hj
  · intro miss j hj
    rw [xt j hj,ite_eq_right (mt test.mp miss),fu _ (by decide),keep.lanes]

/-- After j visits the next parent, if any, has exponent at least 4+j.
The saved prefix still yields the same final result after the pending folds. -/
def Frontier (r : ℕ) (final : Mem D) (j : ℕ) (s : Bank D) : Prop :=
  s "U" 0 = 1 ∧ ∃ i, i ≤ depth r ∧ Pending r i s ∧ (i = 0 ∨ 4+j ≤ parent r i) ∧
    ∃ x, Saved false s (tier r 5 i).cells x ∧ back D r 5 i x = final

theorem start_run (h : Bounds D p e r R v) (start : DownState r final r s) :
    ∃ t, Runs D κ p e prepare s t ∧ Frontier r final 0 t := by
  obtain ⟨t,rt,ft,st⟩ := prepare_run (κ := κ) h start.unit start.stack
  obtain ⟨x,hx,hf⟩ := start.value
  rw [level,height,min_eq_right (depth_bound r)] at hx
  rw [height,min_eq_right (depth_bound r)] at hf
  refine ⟨t,rt,by rw [ft _ (by decide),start.unit],depth r,le_rfl,st,?_,
    x,hx.same (ft _ (by decide)),hf⟩
  cases hd : depth r with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    rw [parent]
    have := (stopped r 5 k).mp
    omega

theorem step_run (pays : LevelSpec D κ p r R v true op)
    (h : Bounds D p e r R v) (hc : Choice e v z a)
    (prev : Frontier r final (2*z+a) s) :
    ∃ t, Runs D κ p e (visit op) s t ∧ Frontier r final (2*z+a+1) t := by
  obtain ⟨hu,i,hi,hs,lo,x,hx,hf⟩ := prev
  by_cases hit : parent r i = degree z a
  · cases i with
    | zero => simp only [parent,degree] at hit; omega
    | succ i =>
      rw [tier_step] at hx
      have hw : (tier r 5 i).child.cells ≤ FlatTree.width r := by
        rw [← tier_step]
        exact fits r 5 _ hi
      obtain ⟨t,rt,ut,st,yes,_⟩ := visit_run pays h hc hu hs
        (σ := tier r 5 i) hit hw hx
      rw [consume,ite_eq_left hit,Nat.add_sub_cancel] at st
      rw [back_step] at hf
      refine ⟨t,rt,ut,i,by omega,st,?_,_,yes hit,hf⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ k =>
        right
        have lt := parent_strict (i := k) (r := r) (by omega)
        rw [show parent r (k+2) = 4+(2*z+a) from hit.trans (by unfold degree; omega)] at lt
        exact lt
  · -- The zero-count instance justifies the full circuit on arbitrary scratch.
    let empty : Shape := ⟨degree z a,0,0⟩
    have zero : empty.child.cells = 0 := by rw [Shape.twice]; simp [empty,Shape.cells]
    have vac : Saved false s empty.child.cells (fun _ => 0) := by
      rw [zero]; intro j hj; omega
    obtain ⟨t,rt,ut,st,_,no⟩ := visit_run pays h hc hu hs (σ := empty)
      rfl (by rw [zero]; omega) vac
    rw [consume,ite_eq_right hit] at st
    refine ⟨t,rt,ut,i,hi,st,by unfold degree at hit; omega,x,?_,hf⟩
    have bound : (tier r 5 i).cells ≤ 2^R := by
      have := fits r 5 i hi
      have := h.active
      omega
    intro j hj
    rw [zero_add,no hit j (hj.trans_le bound)]
    simpa using hx j hj

theorem walk_run (pays : LevelSpec D κ p r R v true op) (h : Bounds D p e r R v)
    (start : Frontier r final 0 s) :
    ∃ t, Runs D κ p e (walk op) s t ∧ Frontier r final (2*v) t := by
  refine Runs.loop_inv (I := fun z => Frontier r final (2*z)) (sz := "choices")
    h.choices start ?_
  intro z hz u hu
  rw [Nat.mul_succ]
  refine Runs.loop_inv (I := fun a => Frontier r final (2*z+a)) (n := 2) rfl hu ?_
  intro a ha w hw
  have hc : Choice (bindVar (bindVar e "split" z) "parity" a) v z a :=
    ⟨by simp [bindVar],by simp [bindVar],hz,ha⟩
  exact step_run pays ((h.bind "split" z).bind "parity" a) hc hw

def fall (op : Node) : Node := .seq [prepare,walk op]

/-- Drop-in replacement for Sweep.fall_run, including the full padded stack. -/
theorem fall_run (pays : LevelSpec D κ p r R v true op) (h : Bounds D p e r R v)
    (start : DownState r final r s) :
    ∃ t, Runs D κ p e (fall op) s t ∧ s "U" 0 = t "U" 0 ∧ Saved false t (2^r) final := by
  obtain ⟨b,rb,hb⟩ := start_run (κ := κ) h start
  obtain ⟨t,rt,ut,i,_,_,lo,x,hx,hf⟩ := walk_run pays h hb
  have done : i = 0 := by
    have := parent_le h.first i
    have := h.cover
    omega
  subst i
  change x = final at hf
  rw [hf,active,add_zero] at hx
  exact ⟨t,.cons rb (.cons rt .nil),start.unit.trans ut.symm,hx⟩

/-- Leave the forward sweep and the leaf multiplication unchanged. -/
def both (fwd rev : Node) : Node := .seq [rise fwd,middle,fall rev]

theorem both_run {fwd rev : Node} (forward : LevelSpec D κ p r R v false fwd)
    (reverse : LevelSpec D κ p r R v true rev) (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y)
    (small : ∀ i < 2^r, zabs (x i) < 2^5) :
    ∃ t, Runs D κ p e (both fwd rev) s t ∧ t "U" 0 = 1 ∧
      Saved false t (2^r) (FlatTree.run D r 5 x y) := by
  obtain ⟨a,ra,ha⟩ := rise_run forward h hu hx hy
  obtain ⟨b,rb,hb⟩ := middle_run (κ := κ) h ready small ha
  obtain ⟨t,rt,ut,out⟩ := fall_run reverse h hb
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),ut.symm.trans hb.unit,?_⟩
  intro j hj
  rw [out j hj]
  change Sweep.result D r x y j = FlatTree.row D (2^r) (Sweep.result D r x y) 0 j
  simp [FlatTree.row,hj]

/-- The wrapper writes four named banks in addition to the writes of
the supplied level. Derive the list directly from the circuit accesses. -/
def changes (extra : List String) := ["spread","tmp","X","input"] ++ extra

theorem local_changes {extra : List String} (h : ∀ b ∈ extra, b ∈ localNames) :
    ∀ b ∈ changes extra, b ∈ localNames := by
  intro b hb
  rcases List.mem_append.mp hb with own|other
  · simp at own
    rcases own with rfl|rfl|rfl|rfl <;> decide
  · exact h b other

def writesOf (g : Implementation) (loops : List (String × Size)) (b : Node) :=
  (b.accesses g loops).filterMap (fun a => if a.write then some a.ref.buf else none)

def indices : List (String × Size) := [("parity",2),("split","choices")]

theorem writes_checked (g : Implementation) (op : Node) :
    ∀ b ∈ writesOf g [] (fall op), b ∈ changes (writesOf g indices op) := by
  have layout : (fall op).accesses g [] = prepare.accesses g [] ++
      ((stageCopy false).accesses g indices ++ (op.accesses g indices ++
        ((takeIf candidateSize).accesses g indices ++ (commit false).accesses g indices))) := by
    simp only [fall,walk,visit,Node.accesses,Node.accessesAll,List.append_nil,indices]
  intro b hb
  unfold writesOf at hb
  rw [layout] at hb
  simp only [List.filterMap_append] at hb
  change b ∈ ["spread","spread","tmp","tmp","tmp","spread"] ++
    (["X"] ++ (writesOf g indices op ++ (["tmp","tmp","tmp","spread"] ++ ["input"]))) at hb
  simp only [changes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
  tauto

/-! ## Circuit charges and scope

Compare against one old candidate sweep with the same payload. This keeps
all payload work, including the price of moving heads at both loop levels.
-/

namespace Cost

def exponent (S : ℕ) : Size := CoeffFFT.Budget.logLength S + .clog2 (.add ell 1)

def program (S : ℕ) (op : Node) : Implementation where
  name := "Ordered inverse"
  sizes := [("K",Stripes.Grid.width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("e",exponent S),("choices",Sweep.bound S)]
  buffers := localNames.map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Inverse",["input","spread","U"],["input"],fall op⟩]

theorem ready (S κ : ℕ) (hs : 0 < S) (op : Node) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S op).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) :=
  Bounds.of_dims hs rfl rfl rfl rfl rfl

/- The calling program must check the supplied inverse in the scope of
the two candidate indices and check all Component declarations together. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 300000 in
theorem valid (S : ℕ) (op : Node)
    (body : op.errors (program S op) [] [] ["parity","split","K","F","lgF","e","choices"] = [])
    (unique : (program S op).implErrors = [])
    (ports : (program S op).ops.flatMap Implementation.opErrors = []) :
    (program S op).Valid := by
  let G := program S op
  have full : G.errors =
      [] ++ G.implErrors ++ [] ++ [] ++ [] ++ G.ops.flatMap Implementation.opErrors ++
        [] ++ [] ++ (((fall op).errors G [] [] ["K","F","lgF","e","choices"]).map
          (fun msg => "algorithm Inverse: " ++ msg) ++ []) := by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  have clean : (fall op).errors (program S op) [] [] ["K","F","lgF","e","choices"] = [] := by
    change ([] ++ (op.errors (program S op) [] []
      ["parity","split","K","F","lgF","e","choices"] ++ [])) ++ [] = []
    rw [body]; rfl
  change G.errors = []
  rw [full]
  unfold G
  rw [unique,ports,clean]
  rfl

variable (g : Implementation) (κ : ℕ) (e : Env)

private def price (b : Node) := (b.work g).eval κ e

private theorem eq_const {x : Size} {n : ℕ} (h : (x == Size.const n) = true) :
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
  · rename_i h; rw [eq_const h]; simp [Size.eval]
  · split
    · rename_i h; rw [eq_const h]; simp [Size.eval]
    · rfl

private theorem times (x y : Size) :
    (Size.times x y).eval κ e = x.eval κ e * y.eval κ e := by
  unfold Size.times
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h|h <;> rw [eq_const h] <;> simp [Size.eval]
  · split
    · rename_i h; rw [eq_const h]; simp [Size.eval]
    · split
      · rename_i h; rw [eq_const h]; simp [Size.eval]
      · rfl

private theorem subst (x : Size) (i : String) (w : Size) :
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

private theorem nil : price g κ e (.seq []) = 0 := rfl

private theorem loop (i : String) (sz : Size) (b : Node) :
    let w := g.resolve sz
    let n := w.eval κ e
    let env := bindVar e i n
    price g κ e (.loop i sz b) =
      n * (price g κ env b + (roundGlue g i w b).eval κ env) := by
  dsimp only [price]
  rw [Node.work,times,subst,plus]

private theorem visit_price (op : Node) :
    price g κ e (visit op) = price g κ e (attempt false op) + price g κ e shift := by
  simp only [visit,attempt,takeIf,cons,nil]
  omega

private theorem plusZero (x : Size) : Size.plus x 0 = x := by
  unfold Size.plus
  split
  · rename_i h; exact (eq_const h).symm
  · exact ite_eq_left rfl

/-- No stack index mentions either candidate variable. The extra four
references contribute zero to both outer head movement charges. -/
private theorem sameGlue (S : ℕ) (op : Node) (i : String) (sz : Size)
    (hi : i = "split" ∨ i = "parity") :
    roundGlue (program S op) i sz (visit op) =
    roundGlue (program S op) i sz (attempt false op) := by
  let G := program S op
  let move := fun r : Ref =>
    let w := G.widthOf r.buf
    if r.idx.linearIn i then Size.times 2 (Size.times (G.resolve (r.idx.coef i)) w)
    else Size.times (G.lengthOf r.buf) w
  have free : ∀ acc, (shift.refs.map move).foldl Size.plus acc = acc := by
    intro acc
    have zero : shift.refs.map move = [0,0,0,0] := by rcases hi with rfl|rfl <;> rfl
    rw [zero]
    simp only [List.foldl_cons,plusZero,List.foldl_nil]
  change ((1 : Size) :: (visit op).refs.map move).foldl Size.plus 0 =
    ((1 : Size) :: (attempt false op).refs.map move).foldl Size.plus 0
  let test := sub (ptr "tmp") (ptr "tmp") (ptr "spread")
  have vr : (visit op).refs = (stageCopy false).refs ++ (op.refs ++
      (((constant "tmp" candidateSize).refs ++ (test.refs ++ shift.refs ++ [])) ++
        ((commit false).refs ++ []))) := by
    simp only [visit,takeIf,Node.refs,Node.refsAll,List.append_assoc,List.append_nil,test]
  have ar : (attempt false op).refs = (stageCopy false).refs ++ (op.refs ++
      ((constant "tmp" candidateSize).refs ++ (test.refs ++ ((commit false).refs ++ [])))) :=
    rfl
  rw [vr,ar]
  simp only [List.map_append,List.map_nil,List.foldl_cons,List.foldl_append,List.foldl_nil,free]

private def shiftCost (K r : Size) : Size :=
  r*((K+K+K+K) + (1+2*K+2*K+2*K))

private def initCost (K r : Size) : Size :=
  let word := K+(K+K+K)
  r*K + (K + r*(((word + 3*(word+1)) + (word + shiftCost K r)) + 1))

set_option maxRecDepth 10000 in
private theorem shift_work (S : ℕ) (op : Node) :
    shift.work (program S op) = shiftCost (Stripes.Grid.width S) (exponent S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

set_option maxRecDepth 10000 in
private theorem prepare_work (S : ℕ) (op : Node) :
    prepare.work (program S op) = initCost (Stripes.Grid.width S) (exponent S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem shift_price (S : ℕ) (op : Node) :
    price (program S op) κ e shift = ringExp S κ * (10 * (dims S κ).K + 1) := by
  rw [price,shift_work]
  let K := (dims S κ).K
  change ringExp S κ * ((K+K+K+K) + (1+2*K+2*K+2*K)) = ringExp S κ * (10*K+1)
  ring

def setupCost (r K : ℕ) := r*K + K + r*(20*K+4+r*(10*K+1))

private theorem prepare_price (S : ℕ) (op : Node) :
    price (program S op) κ e prepare = setupCost (ringExp S κ) (dims S κ).K := by
  rw [price,prepare_work]
  let K := (dims S κ).K
  let r := ringExp S κ
  let subCost := K+(K+K+K)
  change r*K + (K + r*(((subCost + 3*(subCost+1)) +
    (subCost + r*((K+K+K+K)+(1+2*K+2*K+2*K)))) + 1)) = setupCost r K
  unfold setupCost subCost
  ring

/-- All charges added to one old walk. Each shift visits r stack slots,
with four K-bit ports and three references moving at unit speed. -/
def overhead (r v K : ℕ) := setupCost r K + 2*v*(r*(10*K+1))

private theorem walk_price (S : ℕ) (op : Node) :
    price (program S op) κ e (walk op) =
    price (program S op) κ e (Sweep.walk false op) +
      2*Sweep.splits S κ*(ringExp S κ*(10*(dims S κ).K+1)) := by
  have outer (w : Size) :
      roundGlue (program S op) "split" w (.loop "parity" 2 (visit op)) =
      roundGlue (program S op) "split" w (.loop "parity" 2 (attempt false op)) :=
    sameGlue S op "split" w (Or.inl rfl)
  have inner (w : Size) := sameGlue S op "parity" w (Or.inr rfl)
  have count (env : Env) :
      ((program S op).resolve "choices").eval κ env = Sweep.splits S κ := rfl
  have two (env : Env) : ((program S op).resolve 2).eval κ env = 2 := rfl
  simp only [walk,Sweep.walk,loop,outer,inner,count,two,visit_price,shift_price]
  ring

theorem exact_work (S κ : ℕ) (op : Node) :
    ((fall op).work (program S op)).evalK κ =
      ((Sweep.walk false op).work (program S op)).evalK κ +
        overhead (ringExp S κ) (Sweep.splits S κ) (dims S κ).K := by
  change price (program S op) κ (fun _ => 0) (fall op) =
    price (program S op) κ (fun _ => 0) (Sweep.walk false op) + _
  rw [fall,cons,cons,nil,prepare_price,walk_price]
  unfold overhead
  ring

def budget (S : ℕ) : Size :=
  (1 + Sweep.addrBits S * (25 + 22*Sweep.addrBits S)) * Stripes.Grid.width S

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨1,3⟩ := by
  unfold budget Sweep.addrBits Sweep.bound Stripes.Grid.width
  generalize addr S = j
  cases j <;> apply Size.order_sound <;> rfl

theorem overhead_bound (S κ : ℕ) :
    overhead (ringExp S κ) (Sweep.splits S κ) (dims S κ).K ≤ (budget S).evalK κ := by
  let K := (dims S κ).K
  let R := Sweep.R S κ
  let r := ringExp S κ
  let v := Sweep.splits S κ
  have hk : 1 ≤ K := by have := Sweep.signed_room S κ; unfold K; omega
  have hr : r ≤ R := by have := Sweep.capacity S κ; unfold r R; omega
  have hv : 2*v ≤ R := by unfold v R Sweep.R; omega
  have part : r*(10*K+1) ≤ R*(11*K) := Nat.mul_le_mul hr (by omega)
  change overhead r v K ≤ (1 + R*(25+22*R))*K
  unfold overhead setupCost
  calc
    _ ≤ R*K + K + R*(24*K+R*(11*K)) + R*(R*(11*K)) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ hr) _) (Nat.mul_le_mul hr
        (Nat.add_le_add (by omega) part))) (Nat.mul_le_mul hv part)
    _ = _ := by ring

/-- On the actual arena, even r copies of the extra work fit in the
charge for one stage copy. The minimum address width follows from S > 0. -/
private theorem cubic (R : ℕ) (h : 24 ≤ R) :
    R * (1 + R * (25 + 22*R)) ≤ 2^R := by
  induction R, h using Nat.le_induction with
  | base => decide
  | succ R h ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega

theorem scalar_bound (S κ : ℕ) (hs : 0 < S) :
    ringExp S κ * overhead (ringExp S κ) (Sweep.splits S κ) (dims S κ).K ≤
      Sweep.L S κ * (dims S κ).K := by
  have hr : ringExp S κ ≤ Sweep.R S κ := by have := Sweep.capacity S κ; omega
  have hR : 24 ≤ Sweep.R S κ := by
    have := addr_lb hs
    unfold Sweep.R Sweep.splits
    omega
  apply (Nat.mul_le_mul hr (overhead_bound S κ)).trans
  let R := Sweep.R S κ
  change R * ((1 + R * (25 + 22*R)) * (dims S κ).K) ≤ _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (cubic R hR)

private theorem copy_price (S : ℕ) (op : Node) :
    price (program S op) κ e (stageCopy false) = Sweep.L S κ * (dims S κ).K := by
  have shape : (stageCopy false).work (program S op) =
      Sweep.total S * Stripes.Grid.width S := by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  rw [price,shape]
  rfl

private theorem walk_lower (S : ℕ) (op : Node) :
    Sweep.L S κ * (dims S κ).K ≤ price (program S op) κ e (Sweep.walk false op) := by
  have hv : 0 < Sweep.splits S κ := by unfold Sweep.splits; omega
  have count (env : Env) :
      ((program S op).resolve "choices").eval κ env = Sweep.splits S κ := rfl
  have two (env : Env) : ((program S op).resolve 2).eval κ env = 2 := rfl
  simp only [Sweep.walk,loop,count,two]
  apply le_trans _ (Nat.le_mul_of_pos_left _ hv)
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))
  apply le_trans _ (Nat.le_add_right _ _)
  rw [attempt,cons,copy_price]
  exact Nat.le_add_right _ _

private theorem from_zero (x : Size) :
    x.evalK κ ≤ x.eval κ e := by
  unfold Size.evalK
  induction x with
  | const _ | kappa => exact le_rfl
  | var _ => exact Nat.zero_le _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b
  | clog2 _ a => exact Nat.clog_mono_right 2 a
  | pow2 _ a => exact Nat.pow_le_pow_right (by decide) a

private theorem old_lower (S κ : ℕ) (op : Node) :
    ringExp S κ * ((Sweep.walk false op).work (program S op)).evalK κ ≤
      ((Sweep.fall op).work (program S op)).evalK κ := by
  change _ ≤ price (program S op) κ (fun _ => 0) (Sweep.fall op)
  rw [Sweep.fall,loop]
  apply Nat.mul_le_mul (show ringExp S κ ≤
    ((program S op).resolve "e").evalK κ from le_rfl)
  apply le_trans _ (Nat.le_add_right _ _)
  rw [retreat,cons,cons,nil,add_zero]
  exact (from_zero _ _ _).trans (Nat.le_add_left _ _)

/-- Uniform comparison of the two actual Node.work expressions. No
restrictions on the cost, index dependence or head moves of op. -/
theorem speedup (S κ : ℕ) (hs : 0 < S) (op : Node) :
    (ringExp S κ - 1) * ((fall op).work (program S op)).evalK κ ≤
      ((Sweep.fall op).work (program S op)).evalK κ := by
  have spare := (scalar_bound S κ hs).trans (walk_lower κ (fun _ => 0) S op)
  apply le_trans _ (old_lower S κ op)
  rw [exact_work]
  have hr := (ready S κ hs op).first
  let r := ringExp S κ
  let w := ((Sweep.walk false op).work (program S op)).evalK κ
  let c := overhead r (Sweep.splits S κ) (dims S κ).K
  change (r-1)*(w+c) ≤ r*w
  change r*c ≤ w at spare
  have h1 : r-1+1 = r := Nat.sub_add_cancel (by unfold r; omega)
  calc
    _ = (r-1)*w + (r-1)*c := Nat.mul_add _ _ _
    _ ≤ (r-1)*w + w := Nat.add_le_add_left
      ((Nat.mul_le_mul_right c (Nat.sub_le r 1)).trans spare) _
    _ = r*w := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,h1]

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.OrderedBack
