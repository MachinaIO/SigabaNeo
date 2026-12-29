import PE.ExpLUT.MirrorScan
import PE.ExpLUT.MergeScan

/-!
# A forward twiddle at a runtime column width

Only the address width lgF controls the trip count. The marker in L is
sampled at h+j for the source and at j for the end of the column. The last
of h samples gives the strict comparison w < h, initialized to false
when h = 0. After the last active bit the borrow may evolve freely. All subsequent
switches have a zero mask.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.AdaptiveShift

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Room scanTo writes_other writes_before writes_frame)
open RotatePlanes (Plane stream)
open ShiftScan (Marker)

variable {D : Dims} {κ F R w h j r v : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {H : Size} {x : Mem D}

def changes := ["X","B","H","Dg","direct","wrap","L","R"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,localNames]

/-- The first R entries suffice. No initial condition on L below F. -/
def Prefix (s : Bank D) (w R : ℕ) : Prop :=
  ∀ i < R, s "L" (2^R+i) = if w ≤ i then 1 else 0

structure Result (s t : Bank D) (F : ℕ) (y : Mem D) : Prop where
  frame : Preserves s t changes
  out : Has (t "X") 0 F y
  tail : ∀ i, F ≤ i → t "X" i = s "X" i

theorem Result.toShiftScan {y : Mem D} (q : Result s t F y) :
    ShiftScan.Result s t F y :=
  ⟨q.frame.more (by simp [changes,ShiftScan.changes]),q.out,q.tail⟩

structure Ready (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (H : Size) (R w h : ℕ) : Prop where
  room : Room D p e (2^R)
  alloc : 2^R ≤ span p
  small : 2^R < D.q
  address : e "lgF" = R
  width : w ≤ R
  height : h ≤ R
  value : H.eval κ e = h
  stable : ∀ j < R, ∀ i < 2^R, H.eval κ (bindVar (bindVar e "moveBit" j) "c" i) = h

private structure Marks (s : Bank D) (w h F R : ℕ) : Prop where
  ones : ShiftScan.Units s F
  mark : Marker s w F
  strict : s "L" (F+F+R) = if w < h then 1 else 0

private theorem latch_fit (room : Room D p e F) (alloc : F ≤ span p)
    (addr : e "lgF" = R) (hr : R < F) : FitsRef D κ p e latch := by
  change e "F" + e "F" + e "lgF" + 0 + 1 ≤ 3*span p ∧ 0 < 1
  rw [room.f]
  omega

private theorem checkHeight_run (room : Room D p e F) (alloc : F ≤ span p)
    (addr : e "lgF" = R) (hr : R < F) (hw : w ≤ R) (hh : h ≤ R)
    (val : H.eval κ e = h) (one : ShiftScan.Units s F)
    (mark : Marker s w F) (zero : s "R" 0 = 0) :
    ∃ t, Runs D κ p e (checkHeight H) s t ∧ Preserves s t ["L"] ∧ Marks t w h F R := by
  let atStep (i : ℕ) := put s "L" (F+F+R) (if w < i then 1 else 0)
  have z := Runs.copy_one (s := s) (κ := κ) (latch_fit room alloc addr hr)
    (local_fits (b := "R") (by decide))
  have init : Runs D κ p e (.copy latch (ptr "R") 1) s (atStep 0) := by
    simpa [atStep,Stripes.set,Stripes.get,latch,ptr,Index.eval,Size.eval,room.f,addr,zero] using z
  have loop : Runs D κ p e (.loop "sample" H (.copy latch (cell "L" "sample" "F") 1))
      (atStep 0) (atStep h) := by
    refine Runs.loop (v := atStep) val ?_
    intro i hi
    have r := room.bind "sample" i
    have ad : bindVar e "sample" i "lgF" = R := by simp [bindVar,addr]
    have idx : (cell "L" "sample" "F").idx.eval κ (bindVar e "sample" i) = F+i := by
      simp [cell,Index.eval,Size.eval,bindVar,room.f]
    have fit : FitsRef D κ p (bindVar e "sample" i) (cell "L" "sample" "F") := by
      unfold FitsRef
      rw [idx]
      exact ⟨show F+i+1 ≤ 3*span p by omega,by decide⟩
    have run := Runs.copy_one (s := atStep i) (latch_fit r alloc ad hr) fit
    have old : atStep i "L" (F+i) = if w ≤ i then 1 else 0 := by
      simp only [atStep,put,Function.update_self,
        Function.update_of_ne (show F+i ≠ F+F+R by omega),mark i (by omega)]
    rw [Stripes.get,idx,show (cell "L" "sample" "F").buf = "L" from rfl,old] at run
    simpa [Stripes.set,latch,ptr,Index.eval,Size.eval,bindVar,room.f,addr,
      atStep,put,Function.update_idem] using run
  refine ⟨_,.cons init (.cons loop .nil),put_frame _ _ _ _,?_,?_,?_⟩
  · intro i hi
    simp only [atStep,put,Function.update_self,
      Function.update_of_ne (show i ≠ F+F+R by omega),one i hi]
  · intro i hi
    simp only [atStep,put,Function.update_self,
      Function.update_of_ne (show F+i ≠ F+F+R by omega),mark i hi]
  · simp [atStep,put]

private theorem setup_run (a : Ready D κ p e H R w h) (hu : s "U" 0 = 1)
    (pref : Prefix s w R) :
    ∃ t, Runs D κ p e (setup H) s t ∧ Preserves s t ["L","R"] ∧
      Marks t w h (2^R) R ∧ Has (t "R") 0 (2^R) (BitPlanes.mask D (fun _ => false)) := by
  let F := 2^R
  have hr : R < F := Nat.lt_two_pow_self
  have hw := a.width
  have hf : F ≤ span p := a.alloc
  have len : Size.eval κ e "F" = F := a.room.f
  let b := Sweep.writes s "L" F (fun _ => s "U" 0)
  let c := Sweep.writes b "R" F (fun i => b "L" i - b "L" i)
  let d := writeRange c "L" (F+R) F (c "L")
  have rb : Runs D κ p e (scanTo "L" .unit) s b :=
    Sweep.scan_run _ a.room (by decide) (by decide) (by decide)
  have rc : Runs D κ p e (scanTo "R" (.sub "L" "L")) b c :=
    Sweep.scan_run _ a.room (by decide) (by decide) (by decide)
  have data : FitsRef D κ p e (ptr "L") F :=
    ⟨show 0 + F ≤ 3*span p by omega, by omega⟩
  have ext : FitsRef D κ p e (ptr "L" (.add "F" "lgF")) F := by
    change e "F" + e "lgF" + 0 + F ≤ 3*span p ∧ 0 < F
    rw [a.room.f,a.address]
    omega
  have rd : Runs D κ p e (.copy (ptr "L" (.add "F" "lgF")) (ptr "L") "F") c d := by
    simpa [d,ptr,Index.eval,Size.eval,a.room.f,a.address,F] using
      Runs.copy (s := c) len ext data
  have unit (i : ℕ) (hi : i < F) : c "L" i = 1 := by simp [c,b,Sweep.writes,hi,hu]
  have mark : Marker d w F := by
    intro i hi
    by_cases lt : i < R
    · have hz : s "L" (F+i) = if w ≤ i then 1 else 0 := pref i lt
      simp [d,c,b,writeRange,Sweep.writes,show ¬ R ≤ i by omega,hz]
    · simp [d,writeRange,show R ≤ i by omega,show w ≤ i by omega,
        show F+i < F+R+F by omega,unit (F+i-(F+R)) (by omega)]
  have zero (i : ℕ) (hi : i < F) : d "R" i = 0 := by simp [d,c,writeRange,Sweep.writes,hi]
  have ones : ShiftScan.Units d F := by
    intro i hi
    simp [d,writeRange,show ¬ F+R ≤ i by omega,unit i hi]
  obtain ⟨t,rt,ft,mt⟩ := checkHeight_run a.room a.alloc a.address hr hw a.height a.value
    ones mark (zero 0 (by omega))
  refine ⟨t,.cons rb (.cons rc (.cons rd (.cons rt .nil))),?_,mt,?_⟩
  · intro z hz
    simp at hz
    rw [ft _ (by simp [hz])]
    simp [d,c,b,writeRange,Sweep.writes,hz]
  · intro i hi
    simp [ft "R" (by decide),zero i hi,BitPlanes.mask]

private theorem one_ne (D : Dims) : (1 : ZMod D.q) ≠ 0 := by
  intro he
  have hc := BitPlanes.canonical D (fun _ => true) 0
  simp [BitPlanes.mask,he] at hc

private theorem permit_run (room : Room D p e F) (alloc : F ≤ span p)
    (addr : e "lgF" = R) (hr : R < F) (hu : s "U" 0 = 1)
    (m : Marks s w h F R) (hj : j < F) (move : e "moveBit" = j) :
    Runs D κ p e permit s (put s "B" 0 (if h ≤ w ∧ j < w then 1 else 0)) := by
  have upper : FitsRef D κ p e (cell "L" "moveBit" "F") := by
    simp [FitsRef,cell,Index.eval,Size.eval,room.f,move,cap_local (by decide : "L" ∈ localNames)]
    omega
  have b : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have u : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have r := Runs.sel (s := s) b (latch_fit room alloc addr hr) u upper
  let t := put s "B" 0 (if h ≤ w ∧ j < w then 0 else 1)
  have sel : Runs D κ p e (.select (ptr "B") latch (ptr "U") (cell "L" "moveBit" "F")) s t := by
    by_cases bad : w < h
    · simpa [t,latch,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,room.f,move,
        addr,m.strict,hu,bad,one_ne D,show ¬ h ≤ w by omega] using r
    · unfold t
      simp only [show (h ≤ w ∧ j < w) ↔ ¬ w ≤ j by omega, ite_not]
      simpa [latch,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,room.f,move,
        addr,m.strict,hu,bad,m.mark j (by omega)] using r
  have subtr : Runs D κ p e (sub (ptr "B") (ptr "U") (ptr "B")) t
      (put t "B" 0 (t "U" 0 - t "B" 0)) := Runs.sub room.k b u b
  refine .cons sel (.cons ?_ .nil)
  by_cases ok : h ≤ w ∧ j < w <;>
    simpa [t,put,hu,ok,Function.update_idem] using subtr

private def clipped (w h j : ℕ) (g : Plane) : Plane :=
  fun i => if h ≤ w ∧ j < w then g i else false

private theorem restrict_run {g : Plane} (room : Room D p e F)
    (flag : s "B" 0 = if h ≤ w ∧ j < w then 1 else 0)
    (raw : Has (s "Dg") 0 F (BitPlanes.mask D g)) :
    ∃ t, Runs D κ p e restrictMask s t ∧ Preserves s t ["Dg"] ∧
      Has (t "Dg") 0 F (BitPlanes.mask D (clipped w h j g)) := by
  let f := BitPlanes.mask D (clipped w h j g)
  have init : Sweep.writes s "Dg" 0 f = s := by simp [Sweep.writes]
  refine ⟨_,?_,writes_frame (s := s) (z := "Dg") F f,
    fun i hi => by rw [zero_add,writes_before _ hi]⟩
  suffices run : Runs D κ p e restrictMask (Sweep.writes s "Dg" 0 f) (Sweep.writes s "Dg" F f) by
    rwa [init] at run
  refine Runs.loop (v := fun i => Sweep.writes s "Dg" i f)
    (show Size.eval κ e "F" = F from room.f) ?_
  intro i hi
  have fit : FitsRef D κ p (bindVar e "c" i) (cell "Dg") := by
    simpa [FitsRef,cell,Index.eval,Size.eval,bindVar] using
      hi.trans_le (room.fits (by decide : "Dg" ∈ localNames))
  have r := Runs.sel (s := Sweep.writes s "Dg" i f) fit (local_fits (b := "B") (by decide))
    fit (local_fits (b := "B") (by decide))
  have ri := raw i hi
  rw [zero_add] at ri
  rw [← Sweep.writes_succ]
  by_cases ha : h ≤ w ∧ j < w <;>
    simpa [cell,ptr,Stripes.set,Stripes.get,Index.eval,Size.eval,bindVar,
      Sweep.writes_current,writes_other _ (by decide : "B" ≠ "Dg"),
      flag,ha,ri,
      f,clipped,BitPlanes.mask,one_ne D] using r

private theorem Marks.keep {xs : List String} (m : Marks s w h F R) (fr : Preserves s t xs)
    (hl : "L" ∉ xs := by decide) : Marks t w h F R := by
  refine ⟨?_,?_,?_⟩
  · unfold ShiftScan.Units
    rw [fr _ hl]
    exact m.ones
  · unfold Marker
    rw [fr _ hl]
    exact m.mark
  · rw [fr _ hl]
    exact m.strict

private theorem scan_tail {z c a b : String} (len : e "F" = F)
    (run : Runs D κ p e (scanTo z (.choose c a b)) s t) (i : ℕ) (hi : F ≤ i) :
    t "X" i = s "X" i := by
  cases run with
  | loop hv step =>
    rename_i n v
    have he : n = F := hv.symm.trans len
    have inv (k : ℕ) (hk : k ≤ n) : v k "X" i = v 0 "X" i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        refine Eq.trans ?_ (ih (by omega))
        have r := step k hk
        generalize v k = u, v (k+1) = q at r ⊢
        cases r
        by_cases hz : "X" = z <;>
          simp [Stripes.set,cell,Index.eval,Size.eval,bindVar,put,hz,show i ≠ k by omega]
    exact inv n le_rfl

private theorem route_tail (len : e "F" = F)
    (run : Runs D κ p e (MirrorScan.route "moveBit") s t) (i : ℕ) (hi : F ≤ i) :
    t "X" i = s "X" i := by
  cases run with | cons a rest =>
  cases rest with | cons b rest =>
  cases rest with | cons c rest =>
  cases rest with | cons d rest =>
  cases rest
  rw [scan_tail len d i hi,scan_tail len c i hi]
  cases a
  cases b
  rfl

private def dataAt (w h F : ℕ) (x : Mem D) (j : ℕ) : Mem D :=
  if h ≤ w then (ShiftScan.state w h F x (min j w)).2 else x

private structure Progress (s t : Bank D) (w h R : ℕ) (x : Mem D) (j : ℕ) : Prop
    extends Result s t (2^R) (dataAt w h (2^R) x j) where
  marks : Marks t w h (2^R) R
  carry : ∃ c : Plane, Has (t "R") 0 (2^R) (BitPlanes.mask D c) ∧
    (h ≤ w ∧ j < w → c = (ShiftScan.state w h (2^R) x j).1)

private theorem twice_le (R : ℕ) : 2*R ≤ 2^R := by
  cases R with
  | zero => decide
  | succ n =>
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := n))

private theorem advance (a : Ready D κ p e H R w h) (hu : s "U" 0 = 1)
    (hj : j < R) (q : Progress s t w h R x j) :
    ∃ u, Runs D κ p (bindVar e "moveBit" j) (round H) t u ∧
      Progress s u w h R x (j+1) := by
  have hf : R < 2^R := Nat.lt_two_pow_self
  have hw := a.width
  have hh := a.height
  have ha := a.alloc
  have limit := twice_le R
  have room := a.room.bind "moveBit" j
  have move : bindVar e "moveBit" j "moveBit" = j := by simp [bindVar]
  have ut : t "U" 0 = 1 := by rw [q.frame _ (by decide),hu]
  obtain ⟨c,hc,ec⟩ := q.carry
  obtain ⟨b,rb,fb,dir,mask,carry⟩ := ShiftScan.controls_run room (by omega) a.small ut
    q.marks.ones q.marks.mark (by omega) move (a.stable j hj) hc
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),ut]
  have mb := q.marks.keep fb
  have addr : bindVar e "moveBit" j "lgF" = R := by simp [bindVar,a.address]
  have rv := permit_run (κ := κ) room ha addr hf ub mb (hj.trans hf) move
  let v := put b "B" 0 (if h ≤ w ∧ j < w then 1 else 0)
  have fv : Preserves b v ["B"] := put_frame _ _ _ _
  obtain ⟨d,rd,fd,cl⟩ := restrict_run (s := v) (w := w) (h := h) (j := j) room
    (by simp [v,put]) (g := ShiftScan.gate w h j c) (by rw [fv _ (by decide)]; exact mask)
  have f := fv.chain fd
  have pre := fb.chain f
  obtain ⟨u,ru,fu,out⟩ := MirrorScan.route_run (bit := "moveBit") room ha hj move
    (by rw [f _ (by decide)]; exact dir) cl
    (x := dataAt w h (2^R) x j) (by rw [pre _ (by decide)]; exact q.out)
  have fr := pre.chain fu
  refine ⟨u,.cons rb (.cons rv (.cons rd (.cons ru .nil))),
    ⟨q.frame.again (fr.more ?_),?_,?_⟩,q.marks.keep fr,?_⟩
  · simp [ShiftScan.modified,changes]
  · intro i hi
    rw [out i hi,FlatPass.switch,CoeffFFT.tab_at _ _ hi]
    by_cases hit : h ≤ w ∧ j < w
    · rw [ec hit]
      simp only [dataAt,hit.1,ite_true,min_eq_left hit.2.le,min_eq_left (show j+1 ≤ w from hit.2),
        RotatePlanes.scan,clipped,hit]
      exact (ShiftScan.transition (j := j) hit.1 x i hi).2.symm
    · have freeze : dataAt w h (2^R) x (j+1) = dataAt w h (2^R) x j := by
        by_cases ok : h ≤ w
        · simp [dataAt,ok,min_eq_right (show w ≤ j+1 by omega),min_eq_right (show w ≤ j by omega)]
        · simp [dataAt,ok]
      rw [freeze]
      simp [RotatePlanes.scan,clipped,hit]
  · intro i hi
    rw [route_tail room.f ru i hi,pre _ (by decide),q.tail i hi]
  · rw [fu _ (by decide),f _ (by decide)]
    by_cases hit : h ≤ w ∧ j+1 < w
    · rw [ec ⟨hit.1,by omega⟩] at carry
      refine ⟨_,?_,fun _ => rfl⟩
      intro i hi
      rw [carry i hi,BitPlanes.mask,BitPlanes.mask,(ShiftScan.transition (j := j) hit.1 x i hi).1]
    · exact ⟨_,carry,fun h' => (hit h').elim⟩

/-- One circuit handles both active levels and heights past the runtime width. -/
theorem runs_prefix (a : Ready D κ p e H R w h) (hu : s "U" 0 = 1)
    (pref : Prefix s w R) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node H) s t ∧
      Result s t (2^R) (if h ≤ w then (stream w (2^R) (w-h) 0 false 0 x h).2 else x) ∧
      Marker t w (2^R) := by
  obtain ⟨b,rb,fb,mb,zero⟩ := setup_run a hu pref
  have init : Progress s b w h R x 0 := by
    refine ⟨⟨fb.more (by simp [changes]),?_,?_⟩,mb,⟨_,zero,?_⟩⟩
    · rw [fb _ (by decide)]
      simpa [dataAt,ShiftScan.state,stream,RotatePlanes.schedule] using input
    · intro i _
      rw [fb _ (by decide)]
    · intro _
      simp [ShiftScan.state,stream,RotatePlanes.schedule]
  obtain ⟨t,rt,res⟩ := Runs.loop_inv (I := fun j t => Progress s t w h R x j)
    (show Size.eval κ e "lgF" = R from a.address) init (fun _ hj _ q => advance a hu hj q)
  refine ⟨t,.cons rb (.cons rt .nil),?_,res.marks.mark⟩
  by_cases le : h ≤ w
  · simpa only [dataAt,le,ite_true,ShiftScan.state,min_eq_right a.width,
      show w-(w-h) = h by omega] using res.toResult
  · simpa only [dataAt,le,ite_false] using res.toResult

theorem runs (a : Ready D κ p e H R w h) (hu : s "U" 0 = 1)
    (mark : Marker s w (2^R)) (le : h ≤ w) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node H) s t ∧
      Result s t (2^R) (stream w (2^R) (w-h) 0 false 0 x h).2 ∧
      Marker t w (2^R) := by
  have hr : R < 2^R := Nat.lt_two_pow_self
  simpa only [le,ite_true] using runs_prefix a hu (fun i hi => mark i (by omega)) input

/-! ## Starting from one K-word -/

/-- Decrement L[0] from w and latch the first zero in B. The L writes
start at F, so they never touch the countdown. -/
def markStep : Node := .seq [
  .select (ptr "B") (ptr "L") (ptr "B") (ptr "U"),
  .copy (cell "L" "pos" "F") (ptr "B") 1,
  sub (ptr "L") (ptr "L") (ptr "U")]

def markWord : Node := .seq [
  sub (ptr "B") (ptr "U") (ptr "U"),
  .loop "pos" "lgF" markStep]

def fromWord (H : Size) : Node := .seq [markWord, node H]

private structure Countdown (s t : Bank D) (w F j : ℕ) : Prop where
  frame : Preserves s t ["L","B"]
  count : t "L" 0 = (w : ZMod D.q) - j
  flag : t "B" 0 = if w < j then 1 else 0
  saved : ∀ i < j, t "L" (F+i) = if w ≤ i then 1 else 0

private theorem mark_step (room : Room D p e F) (alloc : F ≤ span p) (small : F < D.q)
    (hu : s "U" 0 = 1) (hw : w < F) (hj : j < F) (q : Countdown s t w F j) :
    ∃ u, Runs D κ p (bindVar e "pos" j) markStep t u ∧ Countdown s u w F (j+1) := by
  have hk := (room.bind "pos" j).k
  let env := bindVar e "pos" j
  have u : FitsRef D κ p env (ptr "U") := local_fits (by decide)
  have b : FitsRef D κ p env (ptr "B") := local_fits (by decide)
  have l : FitsRef D κ p env (ptr "L") := local_fits (by decide)
  have unit : t "U" 0 = 1 := by rw [q.frame _ (by decide),hu]
  have he : t "L" 0 = 0 ↔ w = j := by
    rw [q.count,sub_eq_zero]
    constructor
    · intro h
      have val := congrArg ZMod.val h
      rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hw.trans small),
        Nat.mod_eq_of_lt (hj.trans small)] at val
    · intro h
      rw [h]
  let flag : ZMod D.q := if w ≤ j then 1 else 0
  let a := put t "B" 0 flag
  let d := put a "L" (F+j) flag
  have ra : Runs D κ p env (.select (ptr "B") (ptr "L") (ptr "B") (ptr "U")) t a := by
    have r := Runs.sel (s := t) b l b u
    change Runs _ _ _ _ _ _ (put t "B" 0 (if t "L" 0 = 0 then t "U" 0 else t "B" 0)) at r
    rw [unit,q.flag] at r
    rcases lt_trichotomy w j with lt | eq | gt
    · simpa [a,flag,he,lt,lt.ne,lt.le] using r
    · simpa [a,flag,he,eq] using r
    · simpa [a,flag,he,gt.ne',not_le.mpr gt,not_lt.mpr gt.le] using r
  have idx : (cell "L" "pos" "F").idx.eval κ env = F+j := by
    simp [cell,Index.eval,Size.eval,env,bindVar,room.f]
  have ok : FitsRef D κ p env (cell "L" "pos" "F") := by
    unfold FitsRef
    rw [idx]
    exact ⟨show F+j+1 ≤ 3*span p by omega,by decide⟩
  have rd : Runs D κ p env (.copy (cell "L" "pos" "F") (ptr "B") 1) a d := by
    have r := Runs.copy_one (s := a) ok b
    rw [Stripes.set,idx] at r
    simpa [d,Stripes.get,ptr,cell,Index.eval,a,put] using r
  have rz : Runs D κ p env (sub (ptr "L") (ptr "L") (ptr "U")) d
      (put d "L" 0 (d "L" 0 - d "U" 0)) := Runs.sub hk l l u
  refine ⟨_,.cons ra (.cons rd (.cons rz .nil)),?_,?_,?_,?_⟩
  · intro z hz
    have fr := q.frame z hz
    simp at hz
    simp [d,a,put,hz,fr]
  · simp [d,a,put,show 0 ≠ F+j by omega,q.count,unit,sub_sub]
  · simp [d,a,put,flag]
  · intro i hi
    by_cases h : i = j
    · subst i
      simp only [put,d,Function.update_self,Function.update_of_ne (show F+j ≠ 0 by omega)]
      rfl
    · simp only [d,a,put,Function.update_self,Function.update_of_ne (show F+i ≠ 0 by omega),
        Function.update_of_ne (show F+i ≠ F+j by omega),Function.update_of_ne (by decide : "L" ≠ "B")]
      exact q.saved i (by omega)

theorem mark_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (addr : e "lgF" = R) (hw : w ≤ R)
    (hu : s "U" 0 = 1) (word : s "L" 0 = (w : ZMod D.q)) :
    ∃ t, Runs D κ p e markWord s t ∧ Preserves s t ["L","B"] ∧ Prefix t w R := by
  have hr : R < 2^R := Nat.lt_two_pow_self
  have u : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rb : Runs D κ p e (sub (ptr "B") (ptr "U") (ptr "U")) s
      (put s "B" 0 (s "U" 0 - s "U" 0)) := Runs.sub room.k (local_fits (by decide)) u u
  rw [sub_self] at rb
  have init : Countdown s (put s "B" 0 0) w (2^R) 0 :=
    ⟨(put_frame _ _ _ _).more (by simp),by simp [put,word],by simp [put],by simp⟩
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := fun i t => Countdown s t w (2^R) i)
    (show Size.eval κ e "lgF" = R from addr) init (fun _ hj _ q =>
      mark_step room alloc small hu (hw.trans_lt hr) (hj.trans hr) q)
  exact ⟨t,.cons rb (.cons rt .nil),ht.frame,ht.saved⟩

/-- No initial scratch conditions beyond the word L[0] and the unit. -/
theorem runs_word (a : Ready D κ p e H R w h) (hu : s "U" 0 = 1)
    (word : s "L" 0 = (w : ZMod D.q)) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (fromWord H) s t ∧
      Result s t (2^R) (if h ≤ w then (stream w (2^R) (w-h) 0 false 0 x h).2 else x) ∧
      Marker t w (2^R) := by
  obtain ⟨b,rb,fb,pref⟩ := mark_run (κ := κ) a.room a.alloc a.small a.address a.width hu word
  obtain ⟨t,rt,out,m⟩ := runs_prefix a (by rw [fb _ (by decide),hu]) pref
    (x := x) (by rw [fb _ (by decide)]; exact input)
  exact ⟨t,.cons rb (.cons rt .nil),
    ⟨(fb.more (by simp [changes])).again out.frame,out.out,
      fun i hi => by rw [out.tail i hi,fb _ (by decide)]⟩,m⟩

theorem level_ready (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hw : w ≤ R) (hj : e "level" = j) (lt : j < R) :
    Ready D κ p e height R w (j+1) :=
  ⟨b.toRoom,alloc,b.space,b.address,hw,lt,
    congrArg (· + 1) hj,fun _ _ _ _ => congrArg (· + 1) hj⟩

/-! ## Interfaces for the adaptive forward pass -/

/-- A single run rotates all parents, including an empty grid. Only the
level and the arena dimensions need to be present as circuit sizes. -/
theorem runs_grid (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (g : FlatTree.Shape)
    (pref : Prefix s (FlatPass.cols g) R)
    (level : e "level" = j) (hj : j < g.p.l+1)
    (size : g.e+3 ≤ R) (fit : 8*g.cells ≤ 2^R) :
    ∃ t, Runs D κ p e (node height) s t ∧ Preserves s t changes ∧
      (∀ i, 2^R ≤ i → t "X" i = s "X" i) ∧ Marker t (FlatPass.cols g) (2^R) ∧
      ∀ f, FlatTree.Grid.Holds D g (s "X") f →
        FlatTree.Grid.Holds D g (t "X") (fun a k =>
          rotate g.p false (FlatFFT.twiddle (g.p.l+1) 1 j k) (f a k)) := by
  have bits := FlatPass.bits g
  unfold FlatPass.rows at bits
  have hw : FlatPass.cols g ≤ R := by omega
  have le : j+1 ≤ FlatPass.cols g := by
    change j < g.e / 2 + 1 at hj
    unfold FlatPass.cols CoeffFFT.nextExp
    omega
  have ready := level_ready (κ := κ) b alloc hw level (by omega)
  obtain ⟨t,rt,out,mark⟩ := runs_prefix ready hu pref (x := s "X") (by intro i _; rw [zero_add])
  rw [ite_eq_left le] at out
  refine ⟨t,rt,out.frame,out.tail,mark,?_⟩
  intro f input a ha k hk i hi
  have room : FlatPass.Room g.p (2^R) (FlatPass.cols g) (g.p.l+1) a := by
    refine ⟨RotatePlanes.plan_width g.e,g.p.T_eq,?_⟩
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ ha).trans (g.grid.le.trans fit)
  have row := FlatPass.turns_ok room (pow_dvd_pow 2 hw) hj
    (s := ((fun _ => false,s "X"),s "Y")) (x := f a) (input a ha)
  rw [FlatPass.turns_eq] at row
  have addr := out.out _ (room.inside hk hi)
  rw [zero_add] at addr
  exact addr.trans (row k hk i hi)

theorem finish_run (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (pref : Prefix s w R)
    (level : e "level" = j) (le : j+1 ≤ w) (hw : w ≤ R)
    (even : Has (s "Y") 0 (2^R) (MergeScan.broadcast (2^R) w j false x))
    (odd : Has (s "X") 0 (2^R) (MergeScan.broadcast (2^R) w j true x))
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e finish s t ∧ Marker t w (2^R) ∧
      Result s t (2^R)
        (FlatPass.exec (FlatPass.merge (2^R) w j) ((c,x),y)).1.2 := by
  have ready := level_ready (κ := κ) b alloc hw level (by omega)
  obtain ⟨u,ru,out,mark⟩ := runs_prefix ready hu pref odd
  rw [ite_eq_left le] at out
  have rt := Sweep.scan_run (κ := κ) (s := u) (z := "X") (.add "Y" "X") b.toRoom
    (by decide) (by decide) (by decide)
  refine ⟨_,.cons ru (.cons rt .nil),?_,
    out.frame.again ((writes_frame _ _).more (by simp [changes])),?_,?_⟩
  · unfold Marker
    rw [writes_other _ (by decide)]
    exact mark
  · intro i hi
    rw [MergeScan.merge_at c x y hi,zero_add,writes_before _ hi,Sweep.LaneOp.val,
      out.frame "Y" (by decide)]
    simpa only [zero_add] using congrArg₂ (· + ·) (even i hi) (out.out i hi)
  · intro i hi
    simp [Sweep.writes,not_lt.mpr hi,out.tail i hi]

/-! ## Work and space on the FFT arena -/

namespace Cost

def scan := fromWord "height"

def program (S h : ℕ) : Implementation where
  name := "Runtime row rotation"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),("height",.const h)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Shift",["X","U","L"],["X"],scan⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S h : ℕ) : (program S h).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready (S κ : ℕ) (hw : w ≤ Sweep.R S κ) (hh : h ≤ Sweep.R S κ) :
    Ready (dims S κ) κ (Sweep.arena S κ) ((program S h).sizeEnv κ)
      "height" (Sweep.R S κ) w h := by
  have hf : 2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) := (Sweep.span_arena S κ).symm.le
  exact ⟨⟨rfl,rfl,by omega⟩,hf,Sweep.fits_q S κ,rfl,hw,hh,rfl,fun _ _ _ _ => rfl⟩

/-- Count L as scratch even though it carries the width on entry. -/
def scratchBits (S h κ : ℕ) :=
  let g := program S h
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U")).map fun b =>
    b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S h κ : ℕ) :
    scratchBits S h κ = 21 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+0)))))) = _
  unfold a
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def marking (K R : Size) :=
  let ar := K+(K+K+K)
  let choose := K+K+K+K
  ar + R*((choose+(K+ar))+moves K 1)

def overhead (K h : Size) :=
  let tick := K+moves K 1
  match h with
  | .const 0 => K
  | .const 1 => K+tick
  | _ => K+h*tick

def initial (F K h : Size) :=
  let ar := K+(K+K+K)
  F*(K+moves K 1) + (F*(ar+moves K 3) + (F*K + overhead K h))

/-- Two marker reads in controls, one in permit and two nonlinear offsets
in the route contribute to the movement of the outer loop. -/
def perBit (F K R h : Size) :=
  let choose := K+K+K+K
  let ar := K+(K+K+K)
  let row := BitPlanes.Cost.expanded K F (h+R)
  let col := BitPlanes.Cost.expanded K F R
  let restrict := F*(choose+moves K 2)
  let parity := BitPlanes.Gate.expanded K F .parity
  let update := F*(ar+moves K 3) + F*(choose+moves K 4)
  let ctrl := col + (row + (restrict + (parity + update)))
  let selectCost := F*(choose+moves K 4)
  let routeCost := F*K + (F*K + (selectCost + selectCost))
  let full := (3*F)*K
  (ctrl + ((choose + ar) + (restrict + routeCost))) + (moves K 3 + full + full)

def expanded (F K R h : Size) := marking K R + (initial F K h + R*perBit F K R h)

theorem work_expanded (S h : ℕ) :
    scan.work (program S h) =
      expanded (Sweep.total S) (width S) (Sweep.addrBits S) (.const h) := by
  rcases h with _|_|h <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem perBit_eval (F K R h : Size) (κ : ℕ) :
    (perBit F K R h).evalK κ =
      22*K.evalK κ + 1 + F.evalK κ * (105*K.evalK κ + 12 + 4*R.evalK κ + 2*h.evalK κ) := by
  have par : BitPlanes.Gate.expanded K F .parity =
      F * (((K+(K+K+K))+((K+1+(0+1*0))+(K+K))) + moves K 5) := rfl
  unfold perBit
  dsimp only
  rw [par]
  simp only [Size.evalK,Size.eval,moves,BitPlanes.Cost.expanded]
  ring

theorem exact_work (S h κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (scan.work (program S h)).evalK κ =
      5*K + R*(11*K+1) + F*(14*K+2) + h*(3*K+1) + R*(22*K+1+F*(105*K+12+4*R+2*h)) := by
  have over (K : Size) :
      (overhead K (.const h)).evalK κ = K.evalK κ + h*(3*K.evalK κ+1) := by
    rcases h with _|_|h
    · rw [zero_mul,add_zero]
      rfl
    · rw [zero_add,one_mul]
      change K.evalK κ + (K.evalK κ + (1 + 2*K.evalK κ)) = _
      ring
    · change K.evalK κ + (h+2)*(K.evalK κ + (1 + 2*K.evalK κ)) = _
      ring
  have init (F K R : Size) :
      (marking K R).evalK κ + (initial F K (.const h)).evalK κ =
        5*K.evalK κ + R.evalK κ*(11*K.evalK κ+1) + F.evalK κ*(14*K.evalK κ+2) +
          h*(3*K.evalK κ+1) := by
    simp only [Size.evalK] at over
    simp only [marking,initial,Size.evalK,Size.eval,moves,over]
    ring
  have eval (F K R h : Size) : (expanded F K R h).evalK κ =
      (marking K R).evalK κ + ((initial F K h).evalK κ + R.evalK κ * (perBit F K R h).evalK κ) := rfl
  rw [work_expanded,eval,← Nat.add_assoc,init,perBit_eval]
  rfl

/-- Tight in both directions for every height, including inactive rounds.
The envelope is the one already certified for static full-width shifts. -/
theorem bounds (S κ : ℕ) (hh : h ≤ Sweep.R S κ) :
    (scan.work (program S h)).evalK κ ≤ 2 * (ShiftScan.Cost.budget S).evalK κ ∧
    (ShiftScan.Cost.budget S).evalK κ ≤ 2 * (scan.work (program S h)).evalK κ := by
  rw [exact_work]
  let R := Sweep.R S κ
  let F := Sweep.L S κ
  let K := (dims S κ).K
  have hk : 4*R + 6 + 1 < K := Sweep.signed_room S κ
  have hf : 1 ≤ F := Nat.two_pow_pos _
  have hl : h ≤ R := hh
  have heightCost := Nat.mul_le_mul_right (3*K+1) hl
  have init := Nat.mul_le_mul_right (5*K) hf
  have first := Nat.mul_le_mul_left F (show 14*K+2 ≤ 16*K by omega)
  have extra := Nat.mul_le_mul_right (11*K+1+(22*K+1)+(3*K+1)) hf
  have last := Nat.mul_le_mul_left F
    (show 105*K+12+4*R+2*h ≤ 110*K by omega)
  have small := Nat.mul_le_mul_left F (show 11*K+1+(22*K+1)+(3*K+1) ≤ 37*K by omega)
  have log := Nat.mul_le_mul_left R
    (show 11*K+1+(22*K+1)+(3*K+1)+F*(105*K+12+4*R+2*h) ≤ F*(147*K) by
      ring_nf at extra last small ⊢
      omega)
  change 5*K+R*(11*K+1)+F*(14*K+2)+h*(3*K+1)+R*(22*K+1+F*(105*K+12+4*R+2*h)) ≤
    2*((16+140*R)*F*K) ∧
    (16+140*R)*F*K ≤ 2*(5*K+R*(11*K+1)+F*(14*K+2)+h*(3*K+1)+R*(22*K+1+F*(105*K+12+4*R+2*h)))
  ring_nf at init first log heightCost ⊢
  omega

theorem order (S : ℕ) (heightAt : ℕ → ℕ) (hh : ∀ κ, heightAt κ ≤ Sweep.R S κ) :
    IsTheta (fun κ => (scan.work (program S (heightAt κ))).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,hb⟩ := ShiftScan.Cost.budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨u,l⟩ := hb κ hκ
  obtain ⟨a,b⟩ := bounds S κ (hh κ)
  constructor
  · apply a.trans
    rw [mul_comm c, mul_assoc]
    exact Nat.mul_le_mul_left _ u
  · apply l.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ b

/-- At full column width, the two select scans of MirrorScan.route save
more work than the word conversion and the extra clipping scan cost. -/
theorem full_lt (S h κ : ℕ) (hh : h ≤ Sweep.R S κ) :
    (scan.work (program S h)).evalK κ <
      (ShiftScan.Cost.scan.work (ShiftScan.Cost.program S (Sweep.R S κ) h)).evalK κ := by
  rw [exact_work,ShiftScan.Cost.exact_work]
  let R := Sweep.R S κ
  let F := Sweep.L S κ
  let K := (dims S κ).K
  have hr : 2 ≤ R := by unfold R Sweep.R; omega
  have hf : 4 ≤ F := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hk : 4*R + 6 + 1 < K := Sweep.signed_room S κ
  have lo := Nat.mul_le_mul_right (9*K) hf
  have two := Nat.mul_le_mul_left F (show 2 ≤ 2*K by omega)
  have step : 5*K+(21*K+1)+(3*K+1)+F*2 < F*(11*K) := by
    ring_nf at lo two ⊢
    omega
  have all := Nat.mul_lt_mul_of_pos_left step (show 0 < R by omega)
  have init := Nat.mul_le_mul_right (5*K) (show 1 ≤ R by omega)
  change 5*K+R*(11*K+1)+F*(14*K+2)+h*(3*K+1)+R*(22*K+1+F*(105*K+12+4*R+2*h)) <
    F*(15*K+2)+R*(12*K+1+F*(116*K+10+4*R+2*h))
  have heightCost := Nat.mul_le_mul_right (3*K+1) (show h ≤ R from hh)
  ring_nf at all init heightCost ⊢
  omega

/-! ## Reusing a caller's width marker -/

def marked := node "height"

def markerProgram (S h : ℕ) : Implementation :=
  { program S h with algorithms := [⟨"Shift",["X","U","L"],["X"],marked⟩] }

theorem marker_valid (S h : ℕ) : (markerProgram S h).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

/-- Exact cost avoided when a preceding circuit already supplied the marker. -/
theorem marker_saving (S h κ : ℕ) :
    let K := (dims S κ).K
    let R := Sweep.R S κ
    (scan.work (program S h)).evalK κ =
      4*K + R*(11*K+1) + (marked.work (markerProgram S h)).evalK κ := by
  have eq : scan.work (program S h) =
      marking (width S) (Sweep.addrBits S) + marked.work (markerProgram S h) := by
    rw [work_expanded]
    rcases h with _|_|h <;> run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  have cost (K R V : Size) :
      (marking K R + V).evalK κ =
        4*K.evalK κ + R.evalK κ*(11*K.evalK κ+1) + V.evalK κ := by
    simp only [marking,Size.evalK,Size.eval,moves]
    ring
  rw [eq,cost]
  rfl

theorem marker_exact (S h κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (marked.work (markerProgram S h)).evalK κ =
      K + F*(14*K+2) + h*(3*K+1) + R*(22*K+1+F*(105*K+12+4*R+2*h)) := by
  have eq := (marker_saving S h κ).symm.trans (exact_work S h κ)
  dsimp only at eq ⊢
  omega

theorem marker_order (S : ℕ) (heightAt : ℕ → ℕ) (hh : ∀ κ, heightAt κ ≤ Sweep.R S κ) :
    IsTheta (fun κ => (marked.work (markerProgram S (heightAt κ))).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,hb⟩ := ShiftScan.Cost.budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨u,l⟩ := hb κ hκ
  constructor
  · have le := (bounds S κ (hh κ)).1
    rw [marker_saving] at le
    apply ((Nat.le_add_left _ _).trans le).trans
    rw [mul_comm c, mul_assoc]
    exact Nat.mul_le_mul_left _ u
  · apply l.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [marker_exact]
    let R := Sweep.R S κ
    let F := Sweep.L S κ
    let K := (dims S κ).K
    let h := heightAt κ
    change (16+140*R)*F*K ≤ 2*(K+F*(14*K+2)+h*(3*K+1)+R*(22*K+1+F*(105*K+12+4*R+2*h)))
    ring_nf
    omega

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.AdaptiveShift
