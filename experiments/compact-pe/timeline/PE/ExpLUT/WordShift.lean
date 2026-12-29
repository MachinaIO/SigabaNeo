import PE.ExpLUT.AdaptiveShift
import PE.ExpLUT.FFTClock

/-!
# A butterfly rotation with word-valued width and height

The stride for Q is computed once. Its two set bits create two disjoint
copies of the address in each lane. The low copy supplies the direction,
and the high copy aligns source bit h+j with public digit 2R+j.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordShift

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds Room scanTo writes_before writes_other writes_frame)
open RotatePlanes (Plane stream)
open ShiftScan (state)
open AdaptiveShift (Prefix)

variable {D : Dims} {κ r R v w h j i F : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def pitch (n h : ℕ) := n + (n-h)

def packed (D : Dims) (R h : ℕ) : Mem D :=
  fun i => ↑(i*2^pitch R h + i : ℕ)

private theorem packed_lt (b : Bounds D p e r R v) (h : ℕ) (hi : i < 2^R) :
    i*2^pitch R h + i < D.q := by
  have low := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show R ≤ pitch R h from Nat.le_add_right _ _))
  have upper := Nat.mul_le_mul_right (2^pitch R h) (show i+1 ≤ 2^R from hi)
  rw [Nat.succ_mul,← pow_add] at upper
  have room := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show R+pitch R h+1 ≤ D.K by unfold pitch; have := b.small; omega)
  rw [pow_succ] at room
  unfold Dims.q
  omega

theorem packed_digits (b : Bounds D p e r R v) (hh : h ≤ R) (hj : j < R) (hi : i < 2^R) :
    (slice 1 j (packed D R h i).val : ZMod D.q) = BitPlanes.plane D j i ∧
    (slice 1 (2*R+j) (packed D R h i).val : ZMod D.q) = BitPlanes.plane D (h+j) i := by
  have low := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show R ≤ pitch R h from Nat.le_add_right _ _))
  have a := FlatFFT.bit_low low (show j < pitch R h by unfold pitch; omega) i
  have c := FlatFFT.bit_high low (show pitch R h ≤ 2*R+j by unfold pitch; omega) i
  rw [show 2*R+j-pitch R h = h+j by unfold pitch; omega] at c
  simp only [packed,BitPlanes.digit (packed_lt b h hi),BitPlanes.plane,BitPlanes.mask,a,c,and_self]

private theorem grow_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (mark : Prefix s h R) (hj : j < R)
    (val : s "B" 0 = (2 : ZMod D.q)^pitch j h) :
    ∃ t, Runs D κ p (bindVar e "scaleBit" j) grow s t ∧ Preserves s t ["B","H"] ∧
      t "B" 0 = (2 : ZMod D.q)^pitch (j+1) h := by
  let a := bindVar e "scaleBit" j
  have hk := (b.bind "scaleBit" j).k
  have fb : FitsRef D κ p a (ptr "B") := local_fits (by decide)
  have fh : FitsRef D κ p a (ptr "H") := local_fits (by decide)
  have fl : FitsRef D κ p a (cell "L" "scaleBit" "F") := by
    have hr : R < 2^R := Nat.lt_two_pow_self
    simp [FitsRef,cell,Index.eval,Size.eval,a,bindVar,b.f,cap_local (by decide : "L" ∈ localNames)]
    omega
  let x := s "B" 0
  let u := put s "B" 0 (x+x)
  let m := put u "H" 0 (x+x+(x+x))
  have ru : Runs D κ p a (add (ptr "B") (ptr "B") (ptr "B")) s u := Runs.add hk fb fb fb
  have rm : Runs D κ p a (add (ptr "H") (ptr "B") (ptr "B")) u m := by
    simpa [m,u,Stripes.set,Stripes.get,ptr,Index.eval,put,x] using Runs.add (s := u) hk fh fb fb
  have rt := Runs.sel (s := m) fb fl fh fb
  refine ⟨_,.cons ru (.cons rm (.cons rt .nil)),?_,?_⟩
  · intro z hz
    simp at hz
    simp [Stripes.set,m,u,put,ptr,hz]
  · by_cases hit : h ≤ j
    · have step : pitch (j+1) h = pitch j h + 1 + 1 := by unfold pitch; omega
      simp [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,a,bindVar,b.f,m,u,put,
        mark j hj,hit,Sweep.Router.active_one D,x,val,step,pow_succ,mul_two]
    · have step : pitch (j+1) h = pitch j h + 1 := by unfold pitch; omega
      simp [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,a,bindVar,b.f,m,u,put,
        mark j hj,hit,x,val,step,pow_succ,mul_two]

theorem scale_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (height : s "period" 0 = ↑h) (hh : h ≤ R) :
    ∃ t, Runs D κ p e scale s t ∧ Preserves s t ["L","B","H"] ∧
      t "B" 0 = (2 : ZMod D.q)^pitch R h + 1 := by
  have fb : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  let a := put s "L" 0 (↑h)
  have ra : Runs D κ p e (.copy (ptr "L") (ptr "period") 1) s a := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,height,a] using
      Runs.copy_one (s := s) (κ := κ) (p := p) (e := e) (z := ptr "L") (x := ptr "period")
        (local_fits (by decide)) (local_fits (by decide))
  have fa : Preserves s a ["L"] := put_frame _ _ _ _
  obtain ⟨u,ru,fr,mark⟩ := AdaptiveShift.mark_run (s := a) (κ := κ) b.toRoom alloc b.space
    b.address hh hu (by simp [a,put])
  have unit : u "U" 0 = 1 := by rw [fr _ (by decide),fa _ (by decide),hu]
  let m := put u "B" 0 1
  have rm : Runs D κ p e (.copy (ptr "B") (ptr "U") 1) u m := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,unit,m] using Runs.copy_one (s := u) fb fu
  let I := fun j (t : Bank D) => Preserves u t ["B","H"] ∧ t "B" 0 = (2 : ZMod D.q)^pitch j h
  have init : I 0 m := ⟨(put_frame _ _ _ _).more (by simp),by simp [m,put,pitch]⟩
  have step : ∀ j < R, ∀ t, I j t → ∃ y, Runs D κ p (bindVar e "scaleBit" j) grow t y ∧ I (j+1) y := by
    rintro j hj t ⟨ft,vt⟩
    obtain ⟨y,ry,fy,vy⟩ := grow_run (κ := κ) b alloc
      (by unfold Prefix; rw [ft _ (by decide)]; exact mark) hj vt
    exact ⟨_,ry,ft.again fy,vy⟩
  obtain ⟨y,ry,fy,vy⟩ := Runs.loop_inv (I := I) (sz := "lgF") b.address init step
  have rt := Runs.add (s := y) b.k fb fb fu
  refine ⟨_,.cons ra (.cons ru (.cons rm (.cons ry (.cons rt .nil)))),?_,?_⟩
  · have ff := (fa.chain fr).chain fy
    exact (ff.chain (put_frame _ _ _ _)).more (by simp [ptr])
  · have uy : y "U" 0 = 1 := by rw [fy _ (by decide),unit]
    simp [Stripes.set,Stripes.get,ptr,Index.eval,put,vy,uy]

theorem addresses_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (height : s "period" 0 = ↑h) (hh : h ≤ R) :
    ∃ t, Runs D κ p e addresses s t ∧ Preserves s t ["L","B","H","Q"] ∧
      Has (t "Q") 0 (2^R) (packed D R h) := by
  obtain ⟨a,ra,fa,step⟩ := scale_run (κ := κ) b alloc hu height hh
  have u : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rz := Runs.sub (s := a) b.k (local_fits (b := "Q") (by decide)) u u
  rw [sub_self] at rz
  let I := fun j (t : Bank D) => Preserves a t ["Q"] ∧ Has (t "Q") 0 (j+1) (packed D R h)
  have init : I 0 (put a "Q" 0 0) :=
    ⟨put_frame _ _ _ _,fun i hi => by simp [show i = 0 by omega,put,packed]⟩
  suffices loop : ∃ t, Runs D κ p e
      (.loop "c" "F" (add (cell "Q" "c" 1) (cell "Q") (ptr "B"))) (put a "Q" 0 0) t ∧
      I (2^R) t by
    obtain ⟨t,rt,ft,out⟩ := loop
    exact ⟨_,.cons ra (.cons rz (.cons rt .nil)),fa.chain ft,fun i hi => out i (by omega)⟩
  refine Runs.loop_inv (I := I) (sz := "F") b.f init ?_
  rintro j hj t ⟨ft,data⟩
  let env := bindVar e "c" j
  have hf : 2^R < cap D p "Q" := by
    rw [cap_local (by decide)]
    have := Nat.two_pow_pos R
    omega
  have fs : FitsRef D κ p env (cell "Q") := by
    simpa [FitsRef,cell,Index.eval,Size.eval,env,bindVar] using hj.trans hf
  have fd : FitsRef D κ p env (cell "Q" "c" 1) := by
    simpa [FitsRef,cell,Index.eval,Size.eval,env,bindVar,show 1+j = j+1 by omega] using
      (show j+1 < cap D p "Q" by omega)
  have run := Runs.add (s := t) (b.bind "c" j).k fd fs (local_fits (b := "B") (by decide))
  have val : t "Q" j + t "B" 0 = packed D R h (j+1) := by
    rw [ft "B" (by decide),step,← zero_add j,data j (by omega)]
    simp [packed,Nat.succ_mul]
    ring
  have run' : Runs D κ p env (add (cell "Q" "c" 1) (cell "Q") (ptr "B")) t
      (put t "Q" (j+1) (packed D R h (j+1))) := by
    simpa [Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,env,bindVar,
      show 1+j = j+1 by omega,val] using run
  refine ⟨_,run',ft.again (put_frame _ _ _ _),?_⟩
  intro i hi
  by_cases eq : i = j+1
  · simp [put,eq]
  · simpa [put,eq] using data i (by omega)

def Stop (s : Bank D) (R w : ℕ) : Prop :=
  ∀ j < R, s "Q" (2^R+j) = if w ≤ j then 1 else 0

theorem saveWidth_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (width : s "mid" 0 = ↑w) (hw : w ≤ R)
    (q : Has (s "Q") 0 (2^R) (packed D R h)) :
    ∃ t, Runs D κ p e saveWidth s t ∧ Preserves s t ["L","B","Q"] ∧
      Stop t R w ∧ Has (t "Q") 0 (2^R) (packed D R h) := by
  let a := put s "L" 0 (↑w)
  have ra : Runs D κ p e (.copy (ptr "L") (ptr "mid") 1) s a := by
    simpa [a,Stripes.set,Stripes.get,ptr,Index.eval,width] using
      Runs.copy_one (s := s) (κ := κ) (p := p) (e := e) (z := ptr "L") (x := ptr "mid")
        (local_fits (by decide)) (local_fits (by decide))
  obtain ⟨u,ru,fu,mark⟩ := AdaptiveShift.mark_run (κ := κ) (s := a) b.toRoom alloc b.space
    b.address hw hu (by simp [a,put])
  have fit (z : String) (hz : z ∈ localNames) : FitsRef D κ p e (ptr z "F") R := by
    have hr : R < 2^R := Nat.lt_two_pow_self
    have := b.spare
    change e "F"+0+R ≤ cap D p z ∧ 0 < R
    rw [b.f,cap_local hz]
    omega
  let t := writeRange u "Q" (2^R) R (fun i => u "L" (2^R+i))
  have rt : Runs D κ p e (.copy (ptr "Q" "F") (ptr "L" "F") "lgF") u t := by
    simpa [t,ptr,Index.eval,Size.eval,b.f] using
      Runs.copy (s := u) (sz := "lgF") b.address (fit "Q" (by decide)) (fit "L" (by decide))
  refine ⟨_,.cons ra (.cons ru (.cons rt .nil)),?_,?_,?_⟩
  · intro z hz
    simp at hz
    rw [show t z = u z from Function.update_of_ne hz.2.2 _ _,fu _ (by simp [hz])]
    exact Function.update_of_ne hz.1 _ _
  · intro i hi
    simp [t,writeRange,hi,mark i hi]
  · intro i hi
    simpa [t,writeRange,not_le.mpr hi,fu "Q" (by decide),a,put] using q i hi

def changes := ["X","B","H","Q","L","R","direct","wrap","Dg"]

theorem local_changes : ∀ z ∈ changes, z ∈ localNames := by simp [changes,localNames]

structure Ready (s : Bank D) (R w h : ℕ) : Prop where
  addr : Has (s "Q") 0 (2^R) (packed D R h)
  start : Prefix s (w-h) R
  stop : Stop s R w

theorem Ready.keep {xs : List String} (a : Ready s R w h) (f : Preserves s t xs)
    (q : "Q" ∉ xs := by decide) (l : "L" ∉ xs := by decide) :
    Ready t R w h := by
  refine ⟨?_,?_,?_⟩
  · rw [f _ q]; exact a.addr
  · unfold Prefix; rw [f _ l]; exact a.start
  · unfold Stop; rw [f _ q]; exact a.stop

theorem setup_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (width : s "mid" 0 = ↑w) (height : s "period" 0 = ↑h)
    (le : h ≤ w) (hw : w ≤ R) :
    ∃ t, Runs D κ p e setup s t ∧ Preserves s t ["L","B","H","Q","R"] ∧
      Ready t R w h ∧ Has (t "R") 0 (2^R) (BitPlanes.mask D (fun _ => true)) := by
  obtain ⟨a,ra,fa,qa⟩ := addresses_run (κ := κ) b alloc hu height (le.trans hw)
  obtain ⟨u,ru,fu,ju,qu⟩ := saveWidth_run (κ := κ) b alloc (by rw [fa _ (by decide),hu])
    (by rw [fa _ (by decide),width]) hw qa
  let m := put u "L" 0 (↑(w-h : ℕ))
  have fm : Preserves u m ["L"] := put_frame _ _ _ _
  have f := (fa.chain fu).chain fm
  have rm : Runs D κ p e (sub (ptr "L") (ptr "mid") (ptr "period")) u m := by
    have eq : u "mid" 0 - u "period" 0 = ↑(w-h : ℕ) := by
      rw [fu _ (by decide),fu _ (by decide),fa _ (by decide),fa _ (by decide),width,height,
        Nat.cast_sub le]
    simpa [m,Stripes.set,Stripes.get,ptr,Index.eval,eq] using
      Runs.sub (s := u) (κ := κ) (p := p) b.k (local_fits (b := "L") (by decide))
        (local_fits (b := "mid") (by decide)) (local_fits (b := "period") (by decide))
  obtain ⟨d,rd,fd,start⟩ := AdaptiveShift.mark_run (s := m) (κ := κ) b.toRoom alloc b.space
    b.address (show w-h ≤ R by omega) (by rw [f _ (by decide),hu]) (by simp [m,put])
  have un : d "U" 0 = 1 := by rw [fd _ (by decide),f _ (by decide),hu]
  have rt := Sweep.scan_run (s := d) (κ := κ) (z := "R") .unit b.toRoom
    (by decide) (by decide) (by decide)
  refine ⟨_,.cons ra (.cons ru (.cons rm (.cons rd (.cons rt .nil)))),
    ((f.chain fd).chain (writes_frame _ _)).more (by simp),⟨?_,?_,?_⟩,?_⟩
  · rw [writes_other _ (by decide),fd _ (by decide),fm _ (by decide)]
    exact qu
  · unfold Prefix
    rw [writes_other _ (by decide)]
    exact start
  · unfold Stop
    rw [writes_other _ (by decide),fd _ (by decide),fm _ (by decide)]
    exact ju
  · intro i hi
    simp [Sweep.writes,Sweep.LaneOp.val,hi,BitPlanes.mask,un]

private theorem mark_fit {z : String} (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hj : j < R) (move : e "moveBit" = j) (hz : z ∈ localNames) :
    FitsRef D κ p e (cell z "moveBit" "F") := by
  have hr : R < 2^R := Nat.lt_two_pow_self
  simp [FitsRef,cell,Index.eval,Size.eval,b.f,move,cap_local hz]
  omega

theorem digits_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (le : h ≤ w) (hw : w ≤ R) (a : Ready s R w h) (hj : j < R) (move : e "moveBit" = j) :
    ∃ t, Runs D κ p e digits s t ∧ Preserves s t ["H","direct","B"] ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D j) ∧
      Has (t "direct") 0 (2^R) (BitPlanes.plane D (h+j)) ∧
      t "B" 0 = if w ≤ h+j ∧ j < w then 1 else 0 := by
  let u := Sweep.writes s "H" (2^R) (fun i =>
    (Sweep.LaneOp.digit "Q" "moveBit").val κ e s i)
  let d := Sweep.writes u "direct" (2^R) (fun i =>
    (Sweep.LaneOp.digit "Q" (2*"lgF"+"moveBit")).val κ e u i)
  have ru : Runs D κ p e (scanTo "H" (.digit "Q" "moveBit")) s u :=
    Sweep.scan_run _ b.toRoom (by decide) (by decide) (by decide)
  have rd : Runs D κ p e (scanTo "direct" (.digit "Q" (2*"lgF"+"moveBit"))) u d :=
    Sweep.scan_run _ b.toRoom (by decide) (by decide) (by decide)
  have fu : Preserves s u ["H"] := writes_frame _ _
  have fd : Preserves u d ["direct"] := writes_frame _ _
  let m := put d "B" 0 (if w ≤ h+j ∧ j < w then 1 else 0)
  have fm : Preserves d m ["B"] := put_frame _ _ _ _
  have rm : Runs D κ p e (sub (ptr "B") (cell "L" "moveBit" "F") (cell "Q" "moveBit" "F")) d m := by
    have flag : d "L" (2^R+j) - d "Q" (2^R+j) = if w ≤ h+j ∧ j < w then 1 else 0 := by
      rw [fd _ (by decide),fu _ (by decide),fd _ (by decide),fu _ (by decide),
        a.start j hj,a.stop j hj]
      split_ifs <;> first | omega | simp
    simpa [m,Stripes.get,Stripes.set,ptr,cell,Index.eval,Size.eval,b.f,move,flag] using
      Runs.sub (κ := κ) (s := d) b.k (local_fits (b := "B") (by decide))
        (mark_fit (z := "L") b alloc hj move (by decide))
        (mark_fit (z := "Q") b alloc hj move (by decide))
  have addr (i : ℕ) (hi : i < 2^R) : s "Q" i = packed D R h i := by
    simpa using a.addr i hi
  have raw : Has (m "direct") 0 (2^R) (BitPlanes.plane D (h+j)) := by
    rw [fm _ (by decide)]
    intro i hi
    unfold d
    rw [zero_add,writes_before _ hi,Sweep.LaneOp.val,fu _ (by decide),addr i hi]
    simpa [Size.eval,bindVar,b.address,move] using (packed_digits b (le.trans hw) hj hi).2
  refine ⟨_,.cons ru (.cons rd (.cons rm .nil)),(fu.chain fd).chain fm,?_,raw,by simp [m,put]⟩
  rw [fm _ (by decide),fd _ (by decide)]
  intro i hi
  unfold u
  rw [zero_add,writes_before _ hi,Sweep.LaneOp.val,addr i hi]
  simpa [Size.eval,bindVar,move] using (packed_digits b (le.trans hw) hj hi).1

def toggle (w h j : ℕ) (c : Plane) : Plane :=
  fun i => if w ≤ h+j ∧ j < w then i.testBit (h+j) ^^ c i else false

def nextBorrow (w h j : ℕ) (c : Plane) : Plane :=
  fun i => if toggle w h j c i then !(i.testBit j) else c i

private theorem enable_run {c : Plane} (room : Room D p e F)
    (zero : s "Q" 0 = 0) (flag : s "B" 0 = if w ≤ h+j ∧ j < w then 1 else 0)
    (raw : ∀ i < F, s "Dg" i = BitPlanes.plane D (h+j) i -
      BitPlanes.mask D (fun i => !(c i)) i) :
    ∃ t, Runs D κ p e enable s t ∧ Preserves s t ["Dg"] ∧
      Has (t "Dg") 0 F (BitPlanes.mask D (toggle w h j c)) := by
  let f := BitPlanes.mask D (toggle w h j c)
  have init : Sweep.writes s "Dg" 0 f = s := by simp [Sweep.writes]
  refine ⟨_,?_,writes_frame (s := s) (z := "Dg") F f,
    fun i hi => by rw [zero_add,writes_before _ hi]⟩
  suffices run : Runs D κ p e enable (Sweep.writes s "Dg" 0 f) (Sweep.writes s "Dg" F f) by
    rwa [init] at run
  refine Runs.loop (v := fun i => Sweep.writes s "Dg" i f) (sz := "F") room.f ?_
  intro i hi
  have fit : FitsRef D κ p (bindVar e "c" i) (cell "Dg") := by
    simpa [FitsRef,cell,Index.eval,Size.eval,bindVar] using
      hi.trans_le (room.fits (by decide : "Dg" ∈ localNames))
  have r := Runs.sel (s := Sweep.writes s "Dg" i f) fit fit
    (local_fits (b := "Q") (by decide)) (local_fits (b := "B") (by decide))
  have eq : (if s "Dg" i = 0 then s "B" 0 else s "Q" 0) = f i := by
    simp only [raw i hi,sub_eq_zero,zero,flag]
    cases hr : i.testBit (h+j) <;> cases hc : c i <;> by_cases active : w ≤ h+j ∧ j < w <;>
      simp [f,BitPlanes.mask,BitPlanes.plane,hr,hc,toggle,active,Sweep.Router.active_one D,
        (Sweep.Router.active_one D).symm]
  rw [← Sweep.writes_succ]
  simpa [cell,ptr,Stripes.set,Stripes.get,Index.eval,Size.eval,bindVar,Sweep.writes_current,
    writes_other _ (by decide : "Q" ≠ "Dg"),writes_other _ (by decide : "B" ≠ "Dg"),eq] using r

theorem controls_run {c : Plane} (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (le : h ≤ w) (hw : w ≤ R) (a : Ready s R w h) (hj : j < R) (move : e "moveBit" = j)
    (carry : Has (s "R") 0 (2^R) (BitPlanes.mask D (fun i => !(c i)))) :
    ∃ t, Runs D κ p e controls s t ∧ Preserves s t ShiftScan.modified ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D j) ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (toggle w h j c)) ∧
      Has (t "R") 0 (2^R) (BitPlanes.mask D (fun i => !(nextBorrow w h j c i))) := by
  obtain ⟨u,ru,fu,head,row,flag⟩ := digits_run (κ := κ) b alloc le hw a hj move
  let d := Sweep.writes u "Dg" (2^R) (fun i => u "direct" i - u "R" i)
  have rd : Runs D κ p e (scanTo "Dg" (.sub "direct" "R")) u d :=
    Sweep.scan_run _ b.toRoom (by decide) (by decide) (by decide)
  have fd : Preserves u d ["Dg"] := writes_frame _ _
  have zero : d "Q" 0 = 0 := by
    rw [fd _ (by decide),fu _ (by decide)]
    simpa [packed] using a.addr 0 (Nat.two_pow_pos _)
  have raw (i : ℕ) (hi : i < 2^R) : d "Dg" i = BitPlanes.plane D (h+j) i -
      BitPlanes.mask D (fun i => !(c i)) i := by
    simp only [Has,Nat.zero_add] at row carry
    unfold d
    rw [writes_before _ hi,row i hi,fu _ (by decide),carry i hi]
  obtain ⟨y,ry,fy,mask⟩ := enable_run (κ := κ) (w := w) (h := h) (j := j) (c := c) b.toRoom
    zero (by rw [fd _ (by decide)]; exact flag) raw
  have f := (fu.chain fd).chain fy
  have dir : Has (y "H") 0 (2^R) (BitPlanes.plane D j) := by
    rw [fy _ (by decide),fd _ (by decide)]; exact head
  have rt := Sweep.scan_run (s := y) (κ := κ) (z := "R") (.choose "Dg" "H" "R") b.toRoom
    (by decide) (by decide) (by decide)
  refine ⟨_,.cons ru (.cons rd (.cons ry (.cons rt .nil))),
    (f.chain (writes_frame _ _)).more (by simp [ShiftScan.modified]),?_,?_,?_⟩
  · rw [writes_other _ (by decide)]; exact dir
  · rw [writes_other _ (by decide)]; exact mask
  · intro i hi
    simp only [Has,Nat.zero_add] at dir carry mask
    rw [zero_add,writes_before _ hi,Sweep.LaneOp.val,mask i hi,f "R" (by decide),carry i hi,dir i hi]
    cases hg : toggle w h j c i <;>
      simp [nextBorrow,BitPlanes.plane,BitPlanes.mask,hg,Sweep.Router.active_one D]

private theorem transition (le : h ≤ w) (x : Mem D) (hi : i < 2^R) :
    let a := state w h (2^R) x (min j w)
    let b := state w h (2^R) x (min (j+1) w)
    b.1 i = nextBorrow w h j a.1 i ∧
      b.2 i = RotatePlanes.scan a.2 (j,toggle w h j a.1) i := by
  dsimp only
  by_cases active : w ≤ h+j ∧ j < w
  · rw [min_eq_left active.2.le,min_eq_left (show j+1 ≤ w from active.2)]
    obtain ⟨hc,hx⟩ := ShiftScan.transition (j := j) le x i hi
    rw [hc,hx,BitStage.stage_route]
    have same : toggle w h j = ShiftScan.gate w h j := by
      funext c k
      simp [toggle,ShiftScan.gate,ShiftScan.source,active]
    rw [nextBorrow,same,ShiftScan.borrow]
    generalize (state w h (2^R) x j).1 = c
    cases hs : ShiftScan.source w h j i <;> cases he : c i <;>
      simp [ShiftScan.gate,hs,he,RotatePlanes.scan]
  · have eq : min (j+1) w - (w-h) = min j w - (w-h) := by omega
    simp [ShiftScan.state,eq,nextBorrow,toggle,active,RotatePlanes.scan]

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

/-- Both the switch and the borrow are frozen outside [w-h,w). -/
private structure Progress (s t : Bank D) (R w h : ℕ) (x : Mem D) (j : ℕ) : Prop where
  frame : Preserves s t changes
  ready : Ready t R w h
  carry : Has (t "R") 0 (2^R) (BitPlanes.mask D (fun i => !((state w h (2^R) x (min j w)).1 i)))
  out : Has (t "X") 0 (2^R) (state w h (2^R) x (min j w)).2
  tail : ∀ i, 2^R ≤ i → t "X" i = s "X" i

private theorem advance (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (le : h ≤ w) (hw : w ≤ R) (hj : j < R)
    (a : Progress s t R w h x j) :
    ∃ u, Runs D κ p (bindVar e "moveBit" j) round t u ∧ Progress s u R w h x (j+1) := by
  have env := b.bind "moveBit" j
  have move : bindVar e "moveBit" j "moveBit" = j := by simp [bindVar]
  obtain ⟨d,rd,fd,dir,mask,carry⟩ := controls_run (κ := κ) env alloc
    le hw a.ready hj move a.carry
  obtain ⟨u,ru,fu,out⟩ := MirrorScan.route_run (bit := "moveBit") (κ := κ)
    (x := (state w h (2^R) x (min j w)).2) env.toRoom alloc hj move dir mask
    (by rw [fd _ (by decide)]; exact a.out)
  have f := fd.chain fu
  refine ⟨_,.cons rd (.cons ru .nil),a.frame.again (f.more ?_),a.ready.keep f,?_,?_,?_⟩
  · simp [changes,ShiftScan.modified]
  · rw [fu _ (by decide)]
    intro i hi
    rw [carry i hi,BitPlanes.mask,BitPlanes.mask,(transition (j := j) le x hi).1]
  · intro i hi
    rw [out i hi,FlatPass.switch,CoeffFFT.tab_at _ _ hi]
    exact (transition (j := j) le x hi).2.symm
  · intro i hi
    rw [route_tail env.f ru i hi,fd _ (by decide),a.tail i hi]

/-- All banks outside changes, in particular Y and both parameter words,
are preserved. No part of the initial scratch is specified. -/
theorem runs_tail (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (width : s "mid" 0 = ↑w) (height : s "period" 0 = ↑h)
    (le : h ≤ w) (hw : w ≤ R) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (stream w (2^R) (w-h) 0 false 0 x h).2 ∧
      t "Y" = s "Y" ∧ ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  obtain ⟨a,ra,fa,ready,zero⟩ := setup_run (κ := κ) b alloc hu width height le hw
  have init : Progress s a R w h x 0 := by
    refine ⟨fa.more (by simp [changes]),ready,?_,?_,?_⟩
    · simpa [ShiftScan.state,stream,RotatePlanes.schedule] using zero
    · rw [fa _ (by decide)]
      simpa [ShiftScan.state,stream,RotatePlanes.schedule] using input
    · intro i _
      rw [fa _ (by decide)]
  obtain ⟨t,rt,res⟩ := Runs.loop_inv (I := fun j t => Progress s t R w h x j)
    (sz := "lgF") b.address init (fun _ hj _ q => advance b alloc le hw hj q)
  refine ⟨_,.cons ra (.cons rt .nil),res.frame,?_,res.frame "Y" (by decide),res.tail⟩
  simpa only [ShiftScan.state,min_eq_right hw,show w-(w-h) = h by omega] using res.out

/-- The positive-height interface used by a single butterfly. -/
theorem runs (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (width : s "mid" 0 = ↑w) (height : s "period" 0 = ↑h)
    (_pos : 0 < h) (le : h ≤ w) (hw : w ≤ R) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (stream w (2^R) (w-h) 0 false 0 x h).2 := by
  obtain ⟨t,rt,ft,out,_⟩ := runs_tail (κ := κ) b alloc hu width height le hw input
  exact ⟨t,rt,ft,out⟩

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Butterfly with word-valued width and height"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: "mid" :: "period" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"WordShift",["X","U","mid","period"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hs : 0 < S) (κ : ℕ) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) ∧
      2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) :=
  ⟨Bounds.of_dims hs rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le⟩

def scratchBits (S κ : ℕ) :=
  let g := program S
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U" &&
    b.name != "mid" && b.name != "period")).map fun b =>
    b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S κ : ℕ) :
    scratchBits S κ = 24 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+(a+0))))))) = _
  unfold a
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def initial (F K R : Size) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let mark := AdaptiveShift.Cost.marking K R
  let growCost := (ar+(ar+sel))+moves K 1
  let scaleCost := K+(mark+(K+(R*growCost+ar)))
  let init := scaleCost+(ar+F*(ar+moves K 2))
  let saving := K+(mark+R*K)
  init+(saving+(ar+(mark+F*(K+moves K 1))))

/-- Each of the two marker reads advances by one word. The snapshot
offsets are nonlinear, so each incurs a full bank charge. -/
def perBit (F K R : Size) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let digit := fun d : Size => F*(((K+1+(d+1*d))+(K+K))+moves K 2)
  let data := digit R+(digit (2*R+R)+ar)
  let choose := F*(sel+moves K 4)
  let ctrl := data+(F*(ar+moves K 3)+(F*(sel+moves K 2)+choose))
  let route := F*K+(F*K+(choose+choose))
  let full := (3*F)*K
  (ctrl+route)+(moves K 2+full+full)

theorem work_expanded (S : ℕ) :
    let F := Sweep.total S
    let K := width S
    let R := Sweep.addrBits S
    node.work (program S) = initial F K R + R*perBit F K R := by
  dsimp only
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem initial_eval (F K R : Size) (κ : ℕ) :
    (initial F K R).evalK κ =
      27*K.evalK κ+R.evalK κ*(48*K.evalK κ+4)+F.evalK κ*(11*K.evalK κ+2) := by
  have mark : AdaptiveShift.Cost.marking K R =
      (K+(K+K+K))+R*(((K+K+K+K)+(K+(K+(K+K+K))))+moves K 1) := rfl
  unfold initial
  dsimp only
  rw [mark]
  simp only [Size.evalK,Size.eval,moves]
  ring

private theorem perBit_eval (F K R : Size) (κ : ℕ) :
    (perBit F K R).evalK κ =
      8*K.evalK κ+1+F.evalK κ*(76*K.evalK κ+9+8*R.evalK κ) := by
  simp only [perBit,Size.evalK,Size.eval,moves]
  ring

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ =
      27*K+R*(48*K+4)+F*(11*K+2)+R*(8*K+1+F*(76*K+9+8*R)) := by
  have eval (a b c : Size) : (a+b*c).evalK κ = a.evalK κ+b.evalK κ*c.evalK κ := rfl
  rw [work_expanded,eval,initial_eval,perBit_eval]
  rfl

theorem bounds (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    76*R*F*K ≤ (node.work (program S)).evalK κ ∧
      (node.work (program S)).evalK κ ≤ 80*R*F*K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hf : 256 ≤ F := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hk : 4*R + 6 + 1 < K := Sweep.signed_room S κ
  have base := Nat.mul_le_mul_right K hr
  have extra := Nat.mul_le_mul_left R (Nat.mul_le_mul_right K hf)
  have start := Nat.mul_le_mul_left F base
  have step := Nat.mul_le_mul_left (R*F) (show 9+8*R ≤ 2*K by omega)
  have rk := Nat.mul_le_mul_left R (show 5 ≤ K by omega)
  have fk := Nat.mul_le_mul_left F (show 2 ≤ K by omega)
  dsimp only
  change 76*R*F*K ≤ 27*K+R*(48*K+4)+F*(11*K+2)+R*(8*K+1+F*(76*K+9+8*R)) ∧
    27*K+R*(48*K+4)+F*(11*K+2)+R*(8*K+1+F*(76*K+9+8*R)) ≤ 80*R*F*K
  ring_nf at base extra start step rk fk ⊢
  omega

theorem work_le (S κ : ℕ) : (node.work (program S)).evalK κ ≤
    80*Sweep.R S κ*Sweep.L S κ*(dims S κ).K := (bounds S κ).2

theorem order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := ShiftScan.Cost.budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨upper,lower⟩ := h κ hκ
  obtain ⟨lo,hi⟩ := bounds S κ
  have hr : 8 ≤ Sweep.R S κ := by unfold Sweep.R Sweep.splits; omega
  have budget : (node.work (program S)).evalK κ ≤ (ShiftScan.Cost.budget S).evalK κ ∧
      (ShiftScan.Cost.budget S).evalK κ ≤ 2*(node.work (program S)).evalK κ := by
    change _ ≤ (16+140*Sweep.R S κ)*Sweep.L S κ*(dims S κ).K ∧
      (16+140*Sweep.R S κ)*Sweep.L S κ*(dims S κ).K ≤ _
    refine ⟨hi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))),?_⟩
    apply le_trans _ (Nat.mul_le_mul_left 2 lo)
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  constructor
  · exact budget.1.trans (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    exact Nat.mul_le_mul_left _ budget.2

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordShift
