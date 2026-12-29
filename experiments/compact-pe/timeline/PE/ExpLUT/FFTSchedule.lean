import PE.ExpLUT.AdaptiveMarks
import PE.ExpLUT.FFTRecords

/-! # Generating the forward and reverse FFT schedules by scalar arithmetic -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds constant constant_run)

variable {D : Dims} {κ r R v i : ℕ} {p : Plan} {e : Env} {s t b : Bank D} {a : Slot}

structure Head (s : Bank D) (a : Slot) : Prop where
  d : s "spread" 0 = ↑a.degree
  j : s "pos" 0 = ↑a.row

theorem Head.same (q : Head s a) {xs : List String} (f : Preserves s t xs)
    (u : "spread" ∉ xs := by decide) (v : "pos" ∉ xs := by decide) : Head t a :=
  ⟨by rw [f _ u,q.d],by rw [f _ v,q.j]⟩

structure Registers (s : Bank D) (a : Slot) : Prop extends Head s a where
  next : s "mid" 0 = ↑(CoeffFFT.nextExp a.degree)
  incr : s "block" 0 = ↑(a.row+1)
  left : s "tmp" 0 = ↑(flip a).row

theorem Registers.same (q : Registers s a) {xs : List String} (f : Preserves s t xs)
    (u : ∀ z ∈ xs, z ∉ ["spread","pos","mid","block","tmp"]) : Registers t a :=
  ⟨q.toHead.same f (fun h => u _ h (by decide)) (fun h => u _ h (by decide)),
    (congrFun (f _ (fun h => u _ h (by decide))) _).trans q.next,
    (congrFun (f _ (fun h => u _ h (by decide))) _).trans q.incr,
    (congrFun (f _ (fun h => u _ h (by decide))) _).trans q.left⟩

def changes := ["mid","period","block","tmp","tail","other","spread","pos"]

theorem inspect_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1) (ha : live r a) (st : Head s a) :
    ∃ t, Runs D κ p e inspect s t ∧ Preserves s t ["mid","period","block","tmp"] ∧
      Registers t a := by
  obtain ⟨b,rb,fb,bw⟩ := AdaptiveMarks.decode_run (κ := κ) h hu st.d
    (ha.2.1.trans_lt h.level_small)
  have bs := st.same fb
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),hu]
  let u := put b "mid" 0 (b "mid" 0 - b "U" 0)
  let w := put u "block" 0 (u "pos" 0 + u "U" 0)
  let t := put w "tmp" 0 (w "period" 0 - w "block" 0)
  have ru : Runs D κ p e (sub (ptr "mid") (ptr "mid") (ptr "U")) b u :=
    Runs.sub h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have rw' : Runs D κ p e (add (ptr "block") (ptr "pos") (ptr "U")) u w :=
    Runs.add h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have rt : Runs D κ p e (sub (ptr "tmp") (ptr "period") (ptr "block")) w t :=
    Runs.sub h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have frame : Preserves s t ["mid","period","block","tmp"] := by
    intro z hz
    simp at hz
    simp [t,w,u,put,hz,fb z (by simp [hz])]
  refine ⟨t,.cons rb (.cons ru (.cons rw' (.cons rt .nil))),frame,st.same frame,?_,?_,?_⟩
  · have eq : CoeffFFT.nextExp a.degree = a.degree/2+a.degree%2+1 := by
      unfold CoeffFFT.nextExp; omega
    simp [t,w,u,put,bw.cols,ub,eq]
    ring
  · simp [t,w,u,put,bs.j,ub]
  · have enough : a.row+1 ≤ a.degree/2+1 := ha.2.2
    simp [t,w,u,put,bw.rows,bs.j,ub,flip,count,Nat.cast_sub (show a.row ≤ a.degree/2 by omega)]

theorem update_run (h : Bounds D p e r R v) (ha : live r a) (st : Registers s a) :
    ∃ t, Runs D κ p e update s t ∧ Preserves s t ["spread","pos"] ∧ Head t (advance a) := by
  have hd := ha.2.1.trans_lt h.level_small
  have dg := ha.1
  have hj := ha.2.2
  have hl : (flip a).row < D.q := by unfold flip count; dsimp; omega
  have iff : s "tmp" 0 = 0 ↔ a.row+1 = count a.degree := by
    rw [st.left]
    constructor
    · intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hl,ZMod.val_zero] at this
      unfold flip at this
      dsimp at this
      omega
    · intro eq; simp [flip,eq]
  let u := put s "spread" 0 (if s "tmp" 0 = 0 then s "mid" 0 else s "spread" 0)
  let t := put u "pos" 0 (if u "tmp" 0 = 0 then u "tmp" 0 else u "block" 0)
  have fu : FitsRef D κ p e (ptr "spread") := local_fits (by decide)
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have ru : Runs D κ p e (.select (ptr "spread") (ptr "tmp") (ptr "spread") (ptr "mid")) s u :=
    Runs.sel fu ft fu (local_fits (by decide))
  have rt : Runs D κ p e (.select (ptr "pos") (ptr "tmp") (ptr "block") (ptr "tmp")) u t :=
    Runs.sel (local_fits (by decide)) ft (local_fits (by decide)) ft
  refine ⟨t,.cons ru (.cons rt .nil),?_,?_,?_⟩
  · intro z hz; simp at hz; simp [t,u,put,hz]
  all_goals
    by_cases eq : a.row+1 = count a.degree
    · simp [t,u,put,advance,eq,iff.mpr eq,st.next]
    · simp [t,u,put,advance,eq,mt iff.mp eq,st.d,st.incr]

structure Prefix (s : Bank D) (R r i : ℕ) : Prop where
  degree : Recorded s "tail" R r Slot.degree i
  row : Recorded s "other" R r Slot.row i

theorem row_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hi : i < limit r)
    (tick : e "epoch" = i) (hu : s "U" 0 = 1) (st : Head s (entry r i))
    (pre : Prefix s R r i) :
    ∃ t, Runs D κ p e row s t ∧ Preserves s t changes ∧ Head t (entry r (i+1)) ∧
      Prefix t R r (i+1) := by
  have ok := valid h.first i
  obtain ⟨b,rb,fb,bs⟩ := inspect_run (κ := κ) h hu ok st
  obtain ⟨c,rc,fc,cd⟩ := record_run (κ := κ) (a := "spread") (b := "spread")
    h alloc hi tick (by decide) (by decide) (by decide) (by decide) (by decide)
    (pre.degree.same (fb _ (by decide))) bs.d bs.d
  have cs := bs.same fc (by simp)
  obtain ⟨w,rw',fw,wj⟩ := record_run (κ := κ) (a := "pos") (b := "tmp")
    h alloc hi tick (by decide) (by decide) (by decide) (by decide) (by decide)
    (pre.row.same (by rw [fc _ (by decide),fb _ (by decide)])) cs.j cs.left
  obtain ⟨t,rt,ft,hs⟩ := update_run (κ := κ) h ok (cs.same fw (by simp))
  refine ⟨t,.cons rb (.cons rc (.cons rw' (.cons rt .nil))),
    (((fb.chain fc).chain fw).chain ft).more (by simp [changes]),hs,?_,wj.same (ft _ (by decide))⟩
  exact cd.same (by rw [ft _ (by decide),fw _ (by decide)])

theorem generate_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e generate s t ∧ Preserves s t changes ∧ Prefix t R r (limit r) := by
  let b := put s "spread" 0 (↑r)
  let c := put b "pos" 0 0
  have rb : Runs D κ p e (constant "spread" "e") s b :=
    constant_run h.k hu (by decide) (by decide) h.level
  have rc : Runs D κ p e (constant "pos" 0) b c := by
    simpa [c] using constant_run (κ := κ) (p := p) (buf := "pos") (value := 0)
      h.k (show b "U" 0 = 1 by simp [b,put,hu]) (by decide) (by decide) (k := 0) rfl
  let I (i : ℕ) (u : Bank D) :=
    Preserves s u changes ∧ Head u (entry r i) ∧ Prefix u R r i
  have start : I 0 c := by
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro z hz; simp [changes] at hz; simp [c,b,put,hz]
    · simp [c,b,put,entry]
    · simp [c,put,entry]
    all_goals intro j hj; omega
  obtain ⟨t,rt,ft,_,pt⟩ := Runs.loop_inv (I := I) (sz := ticks) (i := "epoch")
    (body := row) (ticks_eval h) start (by
      rintro j hj u ⟨fu,hu',pre⟩
      obtain ⟨v,rv,fv,hv,pv⟩ := row_run (κ := κ) (h.bind "epoch" j) alloc hj
        (by simp [bindVar]) (by rw [fu _ (by decide),hu]) hu' pre
      exact ⟨v,rv,fu.again fv,hv,pv⟩)
  exact ⟨t,.cons rb (.cons rc (.cons rt .nil)),ft,pt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
