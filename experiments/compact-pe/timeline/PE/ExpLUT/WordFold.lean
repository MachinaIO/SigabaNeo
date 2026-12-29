import PE.ExpLUT.FoldScan
import PE.ExpLUT.FFTMux

/-!
# Inverse fold with word-valued column and row exponents

A physical bit loop always runs lgF times. L counts down to the start of
the window, R counts remaining active steps. The word in tmp is nonzero
exactly inside the window. All offsets use the public physical bit.
For arithmetic pairs, select the neighbor first and perform just one
arithmetic pass. Rotation uses the inactive steps before the window
to initialize the borrow from a delayed direction plane.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordFold
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds scanTo writes_before writes_frame writes_other)
open Timeline (mux mux_run entire)
open BitPlanes (plane mask)
open FlatFold (streamTurn sweep)
open CoeffFFT (tab_at)

variable {D : Dims} {κ r R v d a n μ l : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x y : Mem D}

def dataBanks := ["X","Dg","B","H","Z"]
def counters := ["L","R","B","tmp"]
def changes := ["L","R","tmp"] ++ dataBanks

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,dataBanks,localNames]

theorem kept (fr : Preserves s t changes) : Sweep.Kept s t :=
  ⟨congrFun (fr _ (by decide)) 0,fr _ (by decide),fun side => by
    cases side <;> exact fr _ (by decide)⟩

theorem reserved (fr : Preserves s t changes) :
    ∀ b ∈ ["U","spread","input","part","period","mid","block","pos","twiddle","target",
      "stride","other","tail","outside","high"], t b = s b := by
  intro b hb
  apply fr
  simp at hb
  rcases hb with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_) <;> subst b <;> decide

private def done (a n d : ℕ) := min n (d-a)

private theorem cast_zero (h : Bounds D p e r R v) (ha : a ≤ R) :
    (↑a : ZMod D.q) = 0 ↔ a = 0 := by
  have hq := ha.trans_lt ((Nat.lt_two_pow_self (n := R)).trans h.space)
  constructor
  · intro he
    have hv := congrArg ZMod.val he
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hq] using hv
  · rintro rfl; simp

private theorem tick_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (fit : a+n ≤ R)
    (hl : s "L" 0 = ↑(a-d : ℕ)) (hr : s "R" 0 = ↑(n-done a n d : ℕ)) :
    ∃ t, Runs D κ p e tick s t ∧ Preserves s t counters ∧
      t "L" 0 = ↑(a-(d+1) : ℕ) ∧ t "R" 0 = ↑(n-done a n (d+1) : ℕ) ∧
      (t "tmp" 0 = 0 ↔ ¬ (a ≤ d ∧ d < a+n)) := by
  have f (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) := local_fits hb
  have fl := f "L" (by decide)
  have fr := f "R" (by decide)
  have ft := f "tmp" (by decide)
  have fa := f "B" (by decide)
  have fu := f "U" (by decide)
  let z := if s "L" 0 = 0 then s "L" 0 else s "R" 0
  let w := s "R" 0 - z
  let b := put s "tmp" 0 w
  let c := put b "B" 0 (s "L" 0 - s "U" 0)
  let m := put c "L" 0 (if s "L" 0 = 0 then s "L" 0 else s "L" 0 - s "U" 0)
  let q := put m "B" 0 (s "R" 0 - s "U" 0)
  let t := put q "R" 0 (if w = 0 then s "R" 0 else s "R" 0 - s "U" 0)
  have r0 : Runs D κ p e (.select (ptr "tmp") (ptr "L") (ptr "R") (ptr "L")) s
      (put s "tmp" 0 z) := .sel ft fl fr fl
  have r1 : Runs D κ p e (sub (ptr "tmp") (ptr "R") (ptr "tmp")) (put s "tmp" 0 z) b := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,b,w,put,Function.update_idem] using
      Runs.sub (s := put s "tmp" 0 z) h.k ft fr ft
  have r2 : Runs D κ p e (sub (ptr "B") (ptr "L") (ptr "U")) b c := .sub h.k fa fl fu
  have r3 : Runs D κ p e (.select (ptr "L") (ptr "L") (ptr "B") (ptr "L")) c m := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,m,c,b,put] using Runs.sel (s := c) fl fl fa fl
  have r4 : Runs D κ p e (sub (ptr "B") (ptr "R") (ptr "U")) m q := .sub h.k fa fr fu
  have r5 : Runs D κ p e (.select (ptr "R") (ptr "tmp") (ptr "B") (ptr "R")) q t := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,t,q,m,c,b,put] using Runs.sel (s := q) fr ft fa fr
  have left : s "L" 0 = 0 ↔ a ≤ d := by rw [hl,cast_zero h (by omega)]; omega
  have right : s "R" 0 = 0 ↔ a+n ≤ d ∨ n = 0 := by
    rw [hr,cast_zero h (by omega)]; unfold done; omega
  have fire : w = 0 ↔ ¬ (a ≤ d ∧ d < a+n) := by
    dsimp only [w,z]
    by_cases he : s "L" 0 = 0
    · have := left.mp he
      rw [ite_eq_left he,he,sub_zero,right]; omega
    · have := mt left.mpr he
      rw [ite_eq_right he,sub_self]; simp only [true_iff]; omega
  refine ⟨t,.cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 .nil))))),?_,?_,?_,?_⟩
  · intro k hk
    simp [counters] at hk
    simp [t,q,m,c,b,put,hk]
  · change q "L" 0 = _
    have hq : q "L" 0 = if s "L" 0 = 0 then s "L" 0 else s "L" 0 - s "U" 0 := by
      simp [q,m,put]
    rw [hq,if_congr left rfl rfl,hl,hu]
    split
    · rw [show a-d = a-(d+1) by omega]
    · rw [show a-(d+1) = a-d-1 by omega,Nat.cast_sub (show 1 ≤ a-d by omega),Nat.cast_one]
  · have ht : t "R" 0 = if w = 0 then s "R" 0 else s "R" 0 - s "U" 0 := by simp [t,put]
    rw [ht,if_congr fire rfl rfl,hr,hu]
    unfold done
    split
    · rw [show min n (d-a) = min n (d+1-a) by omega]
    · rw [show n-min n (d+1-a) = n-min n (d-a)-1 by omega,
        Nat.cast_sub (show 1 ≤ n-min n (d-a) by omega),Nat.cast_one]
  · simpa [t,q,m,c,b,put] using fire

/-- Each body has to advance only if tmp is nonzero. In that case the
physical bit is exactly the window start plus the logical iteration. -/
private def Body (D : Dims) (κ : ℕ) (p : Plan) (r R v a n : ℕ)
    (body : Node) (I : ℕ → ℕ → Mem D → Mem D → Mem D → Prop) : Prop :=
  ∀ {e : Env} {s : Bank D} {d j : ℕ}, Bounds D p e r R v → e "foldBit" = d →
    d < R → s "U" 0 = 1 →
    (s "tmp" 0 ≠ 0 → d = a+j ∧ j < n) →
    (s "tmp" 0 = 0 → (d < a ∧ j = 0) ∨ j = n) → I d j (s "X") (s "Dg") (s "Z") →
    ∃ t, Runs D κ p e body s t ∧ Preserves s t dataBanks ∧
      I (d+1) (if s "tmp" 0 = 0 then j else j+1) (t "X") (t "Dg") (t "Z")

private theorem window_run {body : Node} {I : ℕ → ℕ → Mem D → Mem D → Mem D → Prop}
    (step : Body D κ p r R v a n body I)
    (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (fit : a+n ≤ R) (hl : s "L" 0 = ↑a) (hr : s "R" 0 = ↑n)
    (init : I 0 0 (s "X") (s "Dg") (s "Z")) :
    ∃ t, Runs D κ p e (window body) s t ∧ Preserves s t changes ∧ I R n (t "X") (t "Dg") (t "Z") := by
  let J := fun d (t : Bank D) => Preserves s t changes ∧ t "L" 0 = ↑(a-d : ℕ) ∧
    t "R" 0 = ↑(n-done a n d : ℕ) ∧ I d (done a n d) (t "X") (t "Dg") (t "Z")
  have base : J 0 s := ⟨fun _ _ => rfl,hl,by simpa [done] using hr,by simpa [done] using init⟩
  have loop : ∃ t, Runs D κ p e (window body) s t ∧ J R t := by
    refine Runs.loop_inv (I := J) (sz := "lgF") h.address base ?_
    rintro d hd u ⟨fr,left,right,cur⟩
    have b := h.bind "foldBit" d
    have unit : u "U" 0 = 1 := by rw [fr _ (by decide),hu]
    obtain ⟨w,rw',fw,lw,rw0,flag⟩ := tick_run (κ := κ) b unit fit left right
    have fire : w "tmp" 0 ≠ 0 → d = a + done a n d ∧ done a n d < n := by
      rw [Ne,flag]; unfold done; omega
    obtain ⟨t,rt,ft,out⟩ := step b (by simp [bindVar]) hd
      (by rw [fw _ (by decide),unit]) fire
      (by rw [flag]; unfold done; omega)
      (by rw [fw _ (by decide),fw "Dg" (by decide),fw "Z" (by decide)]; exact cur)
    refine ⟨t,.cons rw' (.cons rt .nil),fr.again ((fw.chain ft).more (by simp [changes,counters,dataBanks])),
      by rw [ft _ (by decide),lw],by rw [ft _ (by decide),rw0],?_⟩
    have next : (if w "tmp" 0 = 0 then done a n d else done a n d+1) = done a n (d+1) := by
      rw [if_congr flag rfl rfl]; unfold done; split <;> omega
    rwa [next] at out
  obtain ⟨t,rt,fr,_,_,out⟩ := loop
  rw [show done a n R = n by unfold done; omega] at out
  exact ⟨t,rt,fr,out⟩

private theorem generate_run (h : Bounds D p e r R v) (hd : e "foldBit" = d)
    (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e (BitPlanes.generate "H" "F" "foldBit") s t ∧
      Preserves s t ["B","H"] ∧ Has (t "H") 0 (2^R) (plane D d) := by
  obtain ⟨t,rt,ht⟩ := BitPlanes.run (κ := κ) (dst := "H") (len := "F")
    (bit := "foldBit") (d := d) h.k hu h.f h.space (h.toRoom.fits (by decide))
    (by decide) (by decide) (by intros; simp [Size.eval,bindVar,hd])
  exact ⟨t,rt,ht.frame,ht.data⟩

private theorem probe_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hd : e "foldBit" = d) (lt : d < R) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e probe s t ∧ Preserves s t ["B","H"] ∧
      Has (t "H") 0 (2^R) (plane D d) ∧
      Has (t "B") 0 (2^R) (fun i => x (i ^^^ 2^d)) := by
  obtain ⟨u,ru,fu,dir⟩ := generate_run (κ := κ) h hd hu
  obtain ⟨t,rt,ft,out⟩ := FoldScan.neighbors_run (κ := κ) (b := "foldBit") h alloc hd
    (by intros; simp [Size.eval,bindVar,hd]) lt (by rw [fu _ (by decide)]; exact hx) dir
  exact ⟨t,.cons ru (.cons rt .nil),fu.again (ft.more (by simp)),
    by rw [ft _ (by decide)]; exact dir,out⟩

private def Selected (R : ℕ) (x y : Mem D) (j : ℕ) (u w : Mem D) :=
  Has u 0 (2^R) x ∧ (j ≠ 0 → Has w 0 (2^R) y)

private theorem capture_body (alloc : 2^R ≤ span p) :
    Body D κ p r R v a 1 capture
      (fun _ j u w _ => Selected R x (fun i => x (i ^^^ 2^a)) j u w) := by
  intro e s d j h hd lt hu fire _ cur
  obtain ⟨t,rt,ft,_,nb⟩ := probe_run (κ := κ) h alloc hd lt hu cur.1
  obtain ⟨w,rw',fw,out⟩ := mux_run (κ := κ) (dst := "Dg") (flag := "tmp") (no := "Dg")
    h (by decide) (by decide) (by decide) (by decide) (by decide) nb (entire (t "Dg") _)
  refine ⟨w,.cons rt (.cons rw' .nil),(ft.chain fw).more (by simp [dataBanks]),
    by rw [fw _ (by decide),ft _ (by decide)]; exact cur.1,?_⟩
  rw [ft "tmp" (by decide)] at out
  split
  · rename_i he
    intro hj
    rw [ite_eq_left he,ft _ (by decide)] at out
    exact Timeline.prefix_of out (cur.2 hj)
  · rename_i he
    intro _
    have := fire he
    rw [ite_eq_right he,show d = a by omega] at out
    exact out

private theorem commit {j : ℕ} {f : ℕ → Mem D} (op : Sweep.LaneOp)
    (h : Bounds D p e r R v)
    (ha : ∀ b ∈ op.sources, b ∈ localNames) (cur : Has (s "X") 0 (2^R) (f j))
    (next : s "tmp" 0 ≠ 0 → ∀ i < 2^R, op.val κ e s i = f (j+1) i) :
    ∃ t, Runs D κ p e (.seq [scanTo "B" op,mux "X" "tmp" "B" "X"]) s t ∧
      Preserves s t ["B","X"] ∧ Has (t "X") 0 (2^R) (f (if s "tmp" 0 = 0 then j else j+1)) := by
  let z := fun i => op.val κ e s i
  let u := Sweep.writes s "B" (2^R) z
  have ru : Runs D κ p e (scanTo "B" op) s u :=
    Sweep.scan_run op h.toRoom (by decide) (by decide) ha
  have left : Has (u "B") 0 (2^R) z :=
    fun _ hi => by rw [zero_add]; exact writes_before _ hi
  have right : Has (u "X") 0 (2^R) (f j) := by
    unfold u; rw [writes_other _ (by decide)]; exact cur
  obtain ⟨t,rt,ft,out⟩ := mux_run (κ := κ) (dst := "X") (flag := "tmp") h
    (by decide) (by decide) (by decide) (by decide) (by decide) left right
  refine ⟨t,.cons ru (.cons rt .nil),(writes_frame _ _).chain ft,?_⟩
  have ht : u "tmp" = s "tmp" := writes_other _ (by decide)
  rw [ht] at out
  split
  · rename_i he
    rwa [ite_eq_left he] at out
  · rename_i he
    rw [ite_eq_right he] at out
    exact fun i hi => (out i hi).trans (next he i hi)

private theorem mask_zero (f : ℕ → Bool) (i : ℕ) :
    mask D f i = 0 ↔ f i = false := by
  constructor
  · intro he
    have hh := BitPlanes.canonical D f i
    rw [he] at hh
    cases h : f i <;> simp_all
  · intro he
    simp [mask,he]

/-- H[0] is a zero for every bit. Reading it as a scalar avoids a zero
bank and a moving reference in the carry update. -/
private theorem clear_run (h : Bounds D p e r R v) :
    ∃ t, Runs D κ p e clear s t ∧ Preserves s t ["B"] ∧
      Has (t "B") 0 (2^R) (fun i => if s "H" i = 0 then s "Dg" i else s "H" 0) := by
  let y := fun i => if s "H" i = 0 then s "Dg" i else s "H" 0
  have init : Sweep.writes s "B" 0 y = s := by simp [Sweep.writes]
  refine ⟨Sweep.writes s "B" (2^R) y,?_,writes_frame _ _,
    fun i hi => by rw [zero_add]; exact writes_before _ hi⟩
  nth_rw 1 [← init]
  refine Runs.loop (sz := "F") (v := fun j => Sweep.writes s "B" j y) h.f ?_
  intro i hi
  have fit (b : String) (hb : b ∈ localNames) :
      FitsRef D κ p (bindVar e "c" i) (cell b) := by
    simpa [FitsRef,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (h.toRoom.fits hb)
  have sel := Runs.sel (s := Sweep.writes s "B" i y) (fit "B" (by decide))
    (fit "H" (by decide)) (local_fits (b := "H") (by decide)) (fit "Dg" (by decide))
  rw [← Sweep.writes_succ]
  simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,bindVar,
    writes_other _ (show "H" ≠ "B" by decide),writes_other _ (show "Dg" ≠ "B" by decide),y] using sel

private def Turning (R μ n : ℕ) (x : Mem D) (d j : ℕ) (u w z : Mem D) :=
  Has u 0 (2^R) (streamTurn (2^R) μ x j).2 ∧
  (μ+2 ≤ d → j < n → Has w 0 (2^R) (mask D (streamTurn (2^R) μ x j).1)) ∧
  (d = μ+1 → Has z 0 (2^R) (plane D μ))

private theorem turn_body (alloc : 2^R ≤ span p) :
    Body D κ p r R v (μ+2) n turn (Turning R μ n x) := by
  intro e s d j h hd lt hu fire off cur
  let c := fun j => (streamTurn (2^R) μ x j).1
  let y := fun j => (streamTurn (2^R) μ x j).2
  obtain ⟨u,ru,fu,dir,nb⟩ := probe_run (κ := κ) h alloc hd lt hu cur.1
  have ux : Has (u "X") 0 (2^R) (y j) := by rw [fu _ (by decide)]; exact cur.1
  have borrow : s "tmp" 0 ≠ 0 → Has (u "Dg") 0 (2^R) (mask D (c j)) := by
    intro ne
    rw [fu _ (by decide)]
    exact cur.2.1 (by have := fire ne; omega) (fire ne).2
  have data : u "tmp" 0 ≠ 0 → ∀ i < 2^R,
      Sweep.LaneOp.val κ e u i (.choose "Dg" "B" "X") = y (j+1) i := by
    rw [fu _ (by decide)]
    intro ne i hi
    have eq := (fire ne).1
    have uc := borrow ne
    simp only [Has,zero_add] at ux uc nb
    rw [Sweep.LaneOp.val,uc i hi,nb i hi,ux i hi,eq]
    simp only [mask_zero,y,c,streamTurn,tab_at _ _ hi,BitStage.stage_route]
    cases (streamTurn (2^R) μ x j).1 i <;> rfl
  obtain ⟨w,rw',fw,xw⟩ := commit (f := y) (.choose "Dg" "B" "X")
    h (by decide) ux data
  obtain ⟨a,ra,fa,ca⟩ := clear_run (κ := κ) (s := w) h
  obtain ⟨t,rt,ft,ct⟩ := mux_run (κ := κ) (dst := "Dg") (flag := "tmp") (no := "Z")
    h (by decide) (by decide) (by decide) (by decide) (by decide) ca (entire (a "Z") _)
  obtain ⟨b,rb,fb,zb⟩ := Sweep.transfer_run (κ := κ) (toBuf := "Z") (fromBuf := "H")
    h t (by decide) (by decide)
  rw [fu _ (by decide)] at xw
  rw [fa _ (by decide),fw _ (by decide),fu _ (by decide)] at ct
  refine ⟨b,.cons ru (.cons rw' (.cons ra (.cons rt (.cons rb .nil)))),
    ((((fu.chain fw).chain fa).chain ft).chain fb).more (by simp [dataBanks]),?_,?_,?_⟩
  · rw [fb _ (by decide),ft _ (by decide),fa _ (by decide)]
    exact xw
  · rw [fb _ (by decide)]
    intro start live
    split at live
    · rename_i he
      obtain ⟨before,hj⟩ := (off he).resolve_right live.ne
      have old := cur.2.2 (by omega)
      rw [ite_eq_left he,fa _ (by decide),fw _ (by decide),fu _ (by decide)] at ct
      rw [ite_eq_left he,hj]
      intro i hi
      rw [Timeline.prefix_of ct old i hi]
      simp only [plane,mask,streamTurn,tab_at _ _ hi]
    · rename_i ne
      rw [ite_eq_right ne] at ct ⊢
      intro i hi
      have eq := (fire ne).1
      have uc := borrow ne
      simp only [Has,zero_add] at uc dir
      have hz : u "H" 0 = 0 := by
        rw [dir _ (Nat.two_pow_pos _),plane,mask_zero]
        exact Nat.zero_testBit _
      simp only [ct i hi,fw "Dg" (by decide),uc i hi,fw "H" (by decide),dir i hi,plane,hz,eq]
      simp only [mask_zero]
      simp only [c,streamTurn,mask,tab_at _ _ hi]
      cases i.testBit (μ+2+j) <;> simp
  · intro eq
    rw [ft _ (by decide),fa _ (by decide),fw _ (by decide)] at zb
    rw [show μ = d by omega]
    exact Timeline.prefix_of zb dir

private theorem halve_body :
    Body D κ p r R v 0 n halve
      (fun _ j u _ _ => Has u 0 (2^R) (FlatFold.normalize D (2^R) x j)) := by
  intro e s d j h _ _ _ _ _ cur
  obtain ⟨t,rt,ft,out⟩ := commit (κ := κ) (f := FlatFold.normalize D (2^R) x)
    (.half "X") h (by decide) cur (by
      intro _ i hi
      have old := cur i hi
      rw [zero_add] at old
      rw [Sweep.LaneOp.val,old,FlatFold.normalize,tab_at _ _ hi])
  exact ⟨t,rt,ft.more (by simp [dataBanks]),out⟩

private structure Ready (s : Bank D) (R μ l : ℕ) : Prop where
  unit : s "U" 0 = 1
  col : s "mid" 0 = ↑μ
  row : s "period" 0 = ↑l

private theorem Ready.keep (q : Ready s R μ l) (fr : Preserves s t changes) :
    Ready t R μ l :=
  ⟨by rw [fr _ (by decide),q.unit],by rw [fr _ (by decide),q.col],
    by rw [fr _ (by decide),q.row]⟩

private theorem band_run {start len body : Node} {I : ℕ → ℕ → Mem D → Mem D → Mem D → Prop}
    (h : Bounds D p e r R v) (q : Ready s R μ l) (fit : a+n ≤ R)
    (first : Runs D κ p e start s (put s "L" 0 ↑a))
    (count : Runs D κ p e len (put s "L" 0 ↑a) (put (put s "L" 0 ↑a) "R" 0 ↑n))
    (step : Body D κ p r R v a n body I)
    (init : I 0 0 (s "X") (s "Dg") (s "Z")) :
    ∃ t, Runs D κ p e (band start len body) s t ∧ Preserves s t changes ∧ I R n (t "X") (t "Dg") (t "Z") := by
  let u := put (put s "L" 0 ↑a) "R" 0 ↑n
  have fu : Preserves s u changes := by
    apply ((put_frame _ _ _ _).chain (put_frame _ _ _ _)).more
    simp [changes]
  obtain ⟨t,rt,ft,out⟩ := window_run step h (q.keep fu).unit fit
    (by simp [u,put]) (by simp [u,put]) init
  exact ⟨t,.cons first (.cons count (.cons rt .nil)),fu.again ft,out⟩

private theorem one_run (q : Ready s R μ l) :
    Runs D κ p e one (put s "L" 0 ↑a) (put (put s "L" 0 ↑a) "R" 0 ↑(1 : ℕ)) := by
  rw [Nat.cast_one,← q.unit]
  exact Runs.copy_one (z := ptr "R") (x := ptr "U") (local_fits (by decide)) (local_fits (by decide))

private theorem rows_run (h : Bounds D p e r R v) (q : Ready s R μ l) :
    Runs D κ p e rows (put s "L" 0 ↑a) (put (put s "L" 0 ↑a) "R" 0 ↑(l+1 : ℕ)) := by
  rw [Nat.cast_add,Nat.cast_one,← q.unit,← q.row]
  exact Runs.add (z := ptr "R") (x := ptr "period") (y := ptr "U") h.k
    (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))

private theorem col_run (q : Ready s R μ l) :
    Runs D κ p e col s (put s "L" 0 ↑μ) := by
  rw [← q.col]
  exact Runs.copy_one (z := ptr "L") (x := ptr "mid") (local_fits (by decide)) (local_fits (by decide))

private theorem next_run (h : Bounds D p e r R v) (q : Ready s R μ l) :
    Runs D κ p e nextCol s (put s "L" 0 ↑(μ+1 : ℕ)) := by
  rw [Nat.cast_add,Nat.cast_one,← q.unit,← q.col]
  exact Runs.add (z := ptr "L") (x := ptr "mid") (y := ptr "U") h.k
    (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))

private theorem start_run (h : Bounds D p e r R v) (q : Ready s R μ l) :
    Runs D κ p e rowStart s (put s "L" 0 ↑(μ+2 : ℕ)) := by
  have f : FitsRef D κ p e (ptr "L") := local_fits (by decide)
  refine .cons (next_run h q) (.cons ?_ .nil)
  rw [show μ+2 = μ+1+1 by rfl,Nat.cast_add,Nat.cast_one]
  simpa [Stripes.set,Stripes.get,ptr,Index.eval,put,Function.update_idem,q.unit,
    add_assoc,one_add_one_eq_two] using Runs.add (s := put s "L" 0 ↑(μ+1 : ℕ))
      h.k f f (local_fits (b := "U") (by decide))

private theorem end_run (h : Bounds D p e r R v) (q : Ready s R μ l) :
    Runs D κ p e rowEnd s (put s "L" 0 ↑(μ+2+l : ℕ)) := by
  have f : FitsRef D κ p e (ptr "L") := local_fits (by decide)
  refine .cons (start_run h q) (.cons ?_ .nil)
  simpa [Stripes.set,Stripes.get,ptr,Index.eval,put,Function.update_idem,q.row] using
    Runs.add (s := put s "L" 0 ↑(μ+2 : ℕ)) h.k f f (local_fits (b := "period") (by decide))

private theorem pair_run {start : Node} (op : BitStage.Mode)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s R μ l)
    (fit : a < R) (first : Runs D κ p e start s (put s "L" 0 ↑a))
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (pair op start) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) [FlatFold.pair op a] x) := by
  obtain ⟨u,ru,fu,xu,nb⟩ := band_run
    (I := fun _ j u w _ => Selected R x (fun i => x (i ^^^ 2^a)) j u w) h q fit first (one_run q)
    (capture_body (x := x) alloc) ⟨hx,by simp⟩
  have run := Sweep.scan_run (κ := κ) (s := u) (z := "X") (pairOp op) h.toRoom
    (by decide) (by decide) (by cases op <;> decide)
  refine ⟨_,.cons ru (.cons run .nil),
    fu.again ((writes_frame _ _).more (by simp [changes,dataBanks])),?_⟩
  intro i hi
  have h1 := xu i hi
  have h2 := nb (by decide) i hi
  rw [zero_add] at h1 h2
  change _ = CoeffFFT.tab (2^R) 0 (BitStage.stage op a (fun _ => true) x) i
  rw [zero_add,writes_before _ hi,tab_at _ _ hi]
  cases op <;> simp [pairOp,Sweep.LaneOp.val,h1,h2,BitStage.stage,BitStage.combine]

private theorem rotate_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (q : Ready s R μ l) (fit : μ+l+3 ≤ R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e rotate s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) (FlatFold.turn μ (l+1)) x) := by
  have base : Turning R μ (l+1) x 0 0 (s "X") (s "Dg") (s "Z") :=
    ⟨hx,by intro h0; omega,by intro h0; omega⟩
  obtain ⟨t,rt,ft,xt,_⟩ := band_run (κ := κ) h q (by omega : μ+2+(l+1) ≤ R)
    (start_run h q) (rows_run h q) (turn_body alloc) base
  rw [← (FlatFold.streamTurn_eq _ _ _ _).2]
  exact ⟨t,rt,ft,xt⟩

private theorem scale_run (h : Bounds D p e r R v) (q : Ready s R μ l)
    (fit : l+1 ≤ R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e scale s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.normalize D (2^R) x (l+1)) := by
  have zero : Runs D κ p e (sub (ptr "L") (ptr "U") (ptr "U")) s (put s "L" 0 ↑(0 : ℕ)) := by
    have f : FitsRef D κ p e (ptr "U") := local_fits (by decide)
    have r0 := Runs.sub (s := s) h.k (local_fits (b := "L") (by decide)) f f
    rw [sub_self] at r0
    rw [Nat.cast_zero]
    exact r0
  exact band_run (I := fun _ j u _ _ => Has u 0 (2^R) (FlatFold.normalize D (2^R) x j))
    h q (by omega : 0+(l+1) ≤ R) zero (rows_run h q) (halve_body (x := x)) hx

/-- The physical scan count is independent of the two word inputs. No
restriction on the contents of the scratch banks is required. -/
theorem runs {g : FlatTree.Shape} (_hg : 3 ≤ g.e) (hr : g.e+3 ≤ R)
    (b : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑(FlatFold.mu g)) (hrow : s "period" 0 = ↑g.p.l)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.folded D R g x) := by
  have fit : FlatFold.mu g + g.p.l + 3 ≤ R := by rw [(FlatFold.layout g).2]; exact hr
  have q : Ready s R (FlatFold.mu g) g.p.l := ⟨hu,hcol,hrow⟩
  obtain ⟨w,rw',fw,xw⟩ := pair_run (κ := κ) .minus b alloc q
    (by omega : FlatFold.mu g+1 < R) (next_run b q) (x := x) hx
  obtain ⟨y,ry,fy,xy⟩ := rotate_run (κ := κ) b alloc (q.keep fw) fit xw
  have qy := q.keep (fw.again fy)
  obtain ⟨z,rz,fz,xz⟩ := pair_run (κ := κ) .plus b alloc qy
    (by omega : FlatFold.mu g < R) (col_run qy) xy
  have qz := qy.keep fz
  obtain ⟨m,rm,fm,xm⟩ := pair_run (κ := κ) .minus b alloc qz
    (by omega : FlatFold.mu g+2+g.p.l < R) (end_run b qz) xz
  obtain ⟨t,rt,ft,xt⟩ := scale_run (κ := κ) b (qz.keep fm) (by omega) xm
  refine ⟨t,.cons rw' (.cons ry (.cons rz (.cons rm (.cons rt .nil)))),
    fw.again (fy.again (fz.again (fm.again ft))),?_⟩
  simp only [FlatFold.folded,FlatFold.stages,FlatFold.joinOps,FlatFold.sweep_append]
  exact xt

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Word-controlled inverse fold"
  sizes := [("K",width S),("F",Sweep.total S),("e",BitPlanes.Cost.exponent S),
    ("lgF",Sweep.addrBits S),("choices",Sweep.bound S)]
  buffers := ("U" :: "mid" :: "period" :: changes).map fun b => ⟨b,3*"F","K"⟩
  algorithms := [⟨"WordFold",["X","U","mid","period"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

-- As in FoldScan, the kernel checks both circuit reductions by reflexivity.
theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem standalone {S : ℕ} (hS : 0 < S) {g : FlatTree.Shape}
    (hg : 3 ≤ g.e) (hr : g.e+3 ≤ Sweep.R S κ)
    {s : Bank (dims S κ)} {x : Mem (dims S κ)} (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑(FlatFold.mu g)) (hrow : s "period" 0 = ↑g.p.l)
    (hx : Has (s "X") 0 (Sweep.L S κ) x) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S).sizeEnv κ) node s t ∧
      Preserves s t changes ∧ Has (t "X") 0 (Sweep.L S κ)
        (FlatFold.folded (dims S κ) (Sweep.R S κ) g x) := by
  have b : Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) :=
    Bounds.of_dims hS rfl rfl rfl rfl rfl
  exact runs hg hr b (Sweep.span_arena S κ).symm.le hu hcol hrow hx

/-- Count the allocated capacities of the seven non-input scratch banks. -/
def scratchBits (S κ : ℕ) :=
  let g := program S
  ((g.buffers.filter (fun w => w.name != "X" && w.name != "U" &&
    w.name != "mid" && w.name != "period")).map fun w =>
      w.length.eval κ (g.sizeEnv κ) * w.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S κ : ℕ) :
    scratchBits S κ = 21 * Sweep.L S κ * (dims S κ).K := by
  let n := 3 * Sweep.L S κ * (dims S κ).K
  change n+(n+(n+(n+(n+(n+(n+0)))))) = _
  unfold n
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

/-- Each probe pays two full 3F movement charges for the nonlinear
offsets in neighbors. The halving window needs only counter glue. -/
def expanded (K F R : Size) : Size :=
  let sel := K+K+K+K
  let ar := K+(K+K+K)
  let tickCost := sel+(ar+(ar+(sel+(ar+sel))))
  let math := F*(ar+moves K 3)
  let choose := F*(sel+moves K 4)
  let gate := F*(sel+moves K 3)
  let gen := BitPlanes.Cost.expanded K F R
  let read := gen+(F*K+choose)
  let glue := 1+(3*F)*K+(3*F)*K
  let save := R*((tickCost+(read+gate))+glue)
  let single := fun start => (start+(K+save))+math
  let shift := (ar+ar)+(ar+R*((tickCost+(read+((choose+gate)+(gate+(gate+F*K)))))+glue))
  let norm := ar+(ar+R*((tickCost+(math+gate))+1))
  single ar+(shift+(single K+(single ((ar+ar)+ar)+norm)))

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (width S) (Sweep.total S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

def cost (K F R : ℕ) :=
  40*K + F*(30*K+3) + R*(136*K+5+F*(205*K+21+8*R))

theorem exact_work (S κ : ℕ) :
    (node.work (program S)).evalK κ = cost (dims S κ).K (Sweep.L S κ) (Sweep.R S κ) := by
  rw [work_expanded]
  suffices ∀ K F R : Size, (expanded K F R).evalK κ =
      cost (K.evalK κ) (F.evalK κ) (R.evalK κ) from
    this (width S) (Sweep.total S) (Sweep.addrBits S)
  intro K F R
  simp only [expanded,moves,BitPlanes.Cost.expanded,cost,Size.evalK,Size.eval]
  ring

theorem reported_order (S : ℕ) : (node.work (program S)).order = some ⟨3,4⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem work_order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,4⟩ :=
  Size.order_sound (reported_order S)

theorem work_bound (S κ : ℕ) :
    (node.work (program S)).evalK κ ≤ 212 * Sweep.R S κ * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hf : 256 ≤ F := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have scalar := Nat.mul_le_mul_right K hf
  have start : 40*K + F*(30*K+3) ≤ F*(32*K) := by
    have h := Nat.mul_le_mul_left F (show 30*K+3 ≤ 31*K by omega)
    rw [show F*(32*K) = F*K+F*(31*K) by ring]
    exact Nat.add_le_add (by omega) h
  have step : 136*K+5+F*(205*K+21+8*R) ≤ F*(208*K) := by
    have all := Nat.mul_le_mul_left F (show 4*(205*K+21+8*R) ≤ 829*K by omega)
    rw [show F*(4*(205*K+21+8*R)) = 4*(F*(205*K+21+8*R)) by ring,
        show F*(829*K) = 829*(F*K) by ring] at all
    rw [show F*(208*K) = 208*(F*K) by ring]
    omega
  change cost K F R ≤ 212*R*F*K
  exact (Nat.add_le_add start (Nat.mul_le_mul_left R step)).trans
    ((show F*(32*K)+R*(F*(208*K)) = (32+208*R)*F*K by ring).le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordFold
