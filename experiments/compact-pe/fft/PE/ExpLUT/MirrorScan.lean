import PE.ExpLUT.FFTAttempt
import PE.ExpLUT.FlatPass
import PE.ExpLUT.ShiftScan

/-!
# Row reversal in three increasing sweeps

All low targets can be toggled together because they read only high controls.
The middle sweep toggles high targets from the new lows. Repeating the first
sweep completes all exchanges, leaving the middle bit of an odd field alone.

Q starts with physical addresses. Doubling Q after each round makes a fixed
digit read supply the descending control bits, without a descending loop or
an indexed gather. The marker in L selects the active half of each sweep.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.MirrorScan
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatFFT
open Sweep (Room scanTo writes_before writes_frame writes_other)
open RotatePlanes (Plane)

variable {D : Dims} {κ R n w d i r v z a : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def active (high : Bool) (n d : ℕ) : Bool :=
  if high then decide (n ≤ 2*d) else decide (2*d+1 < n)

def edge (high : Bool) (n d : ℕ) : Gate :=
  ⟨d, fun j => active high n d && j.testBit (n-1-d)⟩

def edges (high : Bool) (n t : ℕ) := (List.range t).map (edge high n)

theorem edges_fit (high : Bool) (n : ℕ) : FlatFFT.Fits n (edges high n n) := by
  intro g hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  exact List.mem_range.mp hk

private theorem half_bit (high : Bool) (n t i j : ℕ) :
    (FlatFFT.pull (edges high n t) j).testBit i =
      if i < t ∧ active high n i then j.testBit i ^^ j.testBit (n-1-i)
      else j.testBit i := by
  induction t generalizing j with
  | zero => simp [edges, FlatFFT.pull]
  | succ t ih =>
    have step : FlatFFT.pull (edges high n (t+1)) j =
        FlatFFT.pull (edges high n t) ((edge high n t).read j) := by
      simp [edges, List.range_succ, FlatFFT.pull]
    rw [step, ih, Gate.bit_read, Gate.bit_read]
    simp only [edge]
    by_cases he : i = t
    · subst i
      cases h : active high n t <;> simp
    · have eq : i < t+1 ↔ i < t := by omega
      simp only [he, ite_false, eq]
      split
      · rename_i h
        by_cases hh : active high n t = true
        · have hn : n-1-i ≠ t := by
            have ha := h.2
            cases high <;> simp [active] at ha hh <;> omega
          simp only [hn, ite_false]
        · simp [hh]
      · rfl

def schedule (n : ℕ) := edges false n n ++ edges true n n ++ edges false n n

theorem schedule_eq (n j : ℕ) :
    FlatFFT.pull (schedule n) j = FlatFFT.pull (mirrors n (n/2)) j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have comp : FlatFFT.pull (schedule n) j =
      FlatFFT.pull (edges false n n) (FlatFFT.pull (edges true n n) (FlatFFT.pull (edges false n n) j)) := by
    simp [schedule, FlatFFT.pull]
  rw [comp]
  by_cases hk : k < n
  · rw [mirrors_bit (by omega) hk]
    have hm : k < n/2 ∨ n-n/2 ≤ k ↔ k ≠ n-1-k := by omega
    have hl : n-1-k < n := by omega
    have he : n-1-(n-1-k) = k := by omega
    simp only [half_bit, hm, hk, hl, he, true_and, active, Bool.false_eq_true,
      ite_false, ite_true, decide_eq_true_eq]
    rcases lt_trichotomy k (n-1-k) with h | h | h
    · simp [show 2*k+1 < n by omega, show ¬ n ≤ 2*k by omega,
        show n ≤ 2*(n-1-k) by omega, show ¬ 2*(n-1-k)+1 < n by omega, h.ne]
    · simp [show ¬ 2*k+1 < n by omega, show ¬ n ≤ 2*k by omega, not_not.mpr h]
    · simp [show ¬ 2*k+1 < n by omega, show n ≤ 2*k by omega,
        show 2*(n-1-k)+1 < n by omega, h.ne']
      cases j.testBit k <;> cases j.testBit (n-1-k) <;> rfl
  · have outside (gs : List Gate) (hg : FlatFFT.Fits n gs) :
        (FlatFFT.pull gs j).testBit k = j.testBit k := by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        have ho := hg g (by simp)
        change (g.read (FlatFFT.pull gs j)).testBit k = _
        rw [Gate.bit_read, ite_eq_right (by omega)]
        exact ih fun b hb => hg b (by simp [hb])
    simp only [half_bit, hk, false_and, ite_false, outside _ (mirrors_fits (by omega : 2*(n/2) ≤ n))]

private theorem moves_at (hw : w+n ≤ R) {gs : List Gate} (hg : FlatFFT.Fits n gs)
    (b : FlatPass.State (ZMod D.q)) (j : ℕ) (hi : i < 2^w)
    (hf : j*2^w+i < 2^R) :
    (FlatPass.exec (FlatPass.moves (2^R) w gs) b).1.2 (j*2^w+i) =
      b.1.2 (FlatFFT.pull gs j * 2^w+i) ∧ FlatFFT.pull gs j * 2^w+i < 2^R := by
  induction gs generalizing b with
  | nil => exact ⟨rfl,hf⟩
  | cons g gs ih =>
    have hd : (Linear.liftGate w g).bit < R := by
      have := hg g (by simp)
      change g.bit+w < R
      omega
    let b' := ((b.1.1, FlatPass.rowMove (2^R) w g b.1.2), b.2)
    obtain ⟨eq,ht⟩ := ih (fun a ha => hg _ (by simp [ha])) b'
    have hl := Gate.lt hd ht
    rw [Linear.lift_read _ _ hi] at hl
    refine ⟨eq.trans ?_,hl⟩
    change FlatPass.rowMove _ _ _ _ _ = b.1.2 (g.read (FlatFFT.pull gs j)*2^w+i)
    rw [FlatPass.rowMove, FlatPass.switch, CoeffFFT.tab_at _ _ ht,
      ← Linear.lift_read _ _ hi]
    simp only [RotatePlanes.scan, Gate.read]
    split <;> rfl

theorem schedule_at (hw : w+n ≤ R) (b : FlatPass.State (ZMod D.q)) (hi : i < 2^R) :
    (FlatPass.exec (FlatPass.moves (2^R) w (schedule n)) b).1.2 i =
    (FlatPass.exec (FlatPass.moves (2^R) w (mirrors n (n/2))) b).1.2 i := by
  have fit : FlatFFT.Fits n (schedule n) := by
    intro g hg
    simp only [schedule, List.mem_append] at hg
    rcases hg with (h | h) | h <;> exact edges_fit _ n _ h
  have hm := Nat.mod_lt i (Nat.two_pow_pos w)
  have he : i / 2^w * 2^w + i % 2^w = i := Nat.div_add_mod' i _
  have h1 := (moves_at hw fit b (i/2^w) hm (by rwa [he])).1
  have h2 := (moves_at hw (mirrors_fits (by omega : 2*(n/2) ≤ n)) b (i/2^w) hm
    (by rwa [he])).1
  rw [he,schedule_eq] at h1
  rw [he] at h2
  exact h1.trans h2.symm

/-! A switch with a size expression for the target bit. Both source
windows are copied before the first write to X. -/

private theorem plane_zero (D : Dims) (i k : ℕ) :
    BitPlanes.plane D k i = 0 ↔ i.testBit k = false := by
  rw [← ZMod.val_eq_zero, BitPlanes.plane, BitPlanes.canonical]
  cases i.testBit k <;> decide

theorem route_run {bit : Size} {g : Plane} (room : Room D p e (2^R))
    (alloc : 2^R ≤ span p) (hd : d < R) (hv : bit.eval κ e = d)
    (dir : Has (s "H") 0 (2^R) (BitPlanes.plane D d))
    (mask : Has (s "Dg") 0 (2^R) (BitPlanes.mask D g))
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (route bit) s t ∧ Preserves s t ["X","direct","wrap"] ∧
      Has (t "X") 0 (2^R) (FlatPass.switch (2^R) d g x) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have fit (b : String) (hb : b ∈ localNames) :
      FitsRef D κ p e (ptr b) (2^R) ∧ FitsRef D κ p e (ptr b (.pow2 bit)) (2^R) := by
    simp only [FitsRef, ptr, Index.eval, Size.eval, List.map_nil, List.sum_nil,
      hv, cap_local hb]
    exact ⟨⟨by omega,Nat.two_pow_pos _⟩,⟨by omega,Nat.two_pow_pos _⟩⟩
  obtain ⟨hx,hx'⟩ := fit "X" (by decide)
  let a := writeRange s "direct" 0 (2^R) (fun j => s "X" (2^d+j))
  let b := writeRange a "wrap" (2^d) (2^R) (a "X")
  have ra : Runs D κ p e (.copy (ptr "direct") (ptr "X" (.pow2 bit)) "F") s a := by
    simpa [a,ptr,Index.eval,Size.eval,hv] using
      Runs.copy (s := s) (sz := "F") room.f (fit "direct" (by decide)).1 hx'
  have rb : Runs D κ p e (.copy (ptr "wrap" (.pow2 bit)) (ptr "X") "F") a b := by
    simpa [b,ptr,Index.eval,Size.eval,hv] using
      Runs.copy (s := a) (sz := "F") room.f (fit "wrap" (by decide)).2 hx
  let u := Sweep.writes b "direct" (2^R) (fun i =>
    if b "H" i = 0 then b "direct" i else b "wrap" i)
  have ru : Runs D κ p e (scanTo "direct" (.choose "H" "wrap" "direct")) b u :=
    Sweep.scan_run _ room (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have rt := Sweep.scan_run (κ := κ) (s := u) (z := "X") (.choose "Dg" "direct" "X")
    room (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  refine ⟨_,.cons ra (.cons rb (.cons ru (.cons rt .nil))),?_,?_⟩
  · intro k hk
    simp at hk
    simp [Sweep.writes,u,b,a,writeRange,hk]
  · intro i hi
    simp only [Has,zero_add] at input dir mask
    have hn := BitStage.flip_lt hd hi
    have other : u "direct" i = x (i ^^^ 2^d) := by
      unfold u
      rw [writes_before _ hi,show b "H" = s "H" by simp [b,a,writeRange],dir i hi]
      simp only [plane_zero]
      cases h : i.testBit d with
      | false =>
        rw [BitStage.flip_up h, Nat.add_comm i] at hn ⊢
        simp [b,a,writeRange,hi,input _ hn]
      | true =>
        have eq : b "wrap" (2^d + (i ^^^ 2^d)) = x (i ^^^ 2^d) := by
          simp [b,a,writeRange,hn,input _ hn]
        rw [BitStage.flip_down h] at eq
        exact eq
    have mx : u "X" = s "X" := by simp [u,Sweep.writes,b,a,writeRange]
    have mg : u "Dg" = s "Dg" := by simp [u,Sweep.writes,b,a,writeRange]
    rw [zero_add,writes_before _ hi,FlatPass.switch,CoeffFFT.tab_at _ _ hi]
    simp only [Sweep.LaneOp.val,mx,mg,other,input _ hi,mask _ hi,
      ← ZMod.val_eq_zero,BitPlanes.canonical,RotatePlanes.scan]
    cases g i <;> simp

def scratch := ["B","H","Dg","Q","X","direct","wrap"]
def changes := ["L","R","B","H","Dg","Q","X","direct","wrap"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

structure Marked (s : Bank D) (n F : ℕ) : Prop where
  mark : ShiftScan.Marker s n F
  zero : ∀ i < F, s "R" i = 0

theorem Marked.keep {F : ℕ} (h : Marked s n F) (f : Preserves s t scratch) :
    Marked t n F := by
  constructor
  · unfold ShiftScan.Marker
    rw [f _ (by decide)]
    exact h.mark
  · rw [f _ (by decide)]
    exact h.zero

def mask (high : Bool) (n w d : ℕ) : Plane :=
  fun i => active high n d && i.testBit (n-1-d+w)

private theorem restrict_run (high : Bool) (room : Room D p e (2^R))
    (alloc : 2^R ≤ span p) (mark : Marked s n (2^R)) (hd : d < n) (hn : n ≤ R)
    (move : e "mirrorBit" = d)
    (raw : Has (s "Dg") 0 (2^R) (BitPlanes.plane D (n-1-d+w))) :
    ∃ t, Runs D κ p e (restrictMask high) s t ∧ Preserves s t ["Dg"] ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (mask high n w d)) := by
  let f := BitPlanes.mask D (mask high n w d)
  have init : Sweep.writes s "Dg" 0 f = s := by simp [Sweep.writes]
  have one : (1 : ZMod D.q) ≠ 0 := by
    intro he
    have := BitPlanes.canonical D (fun _ => true) 0
    simp [BitPlanes.mask,he] at this
  have hr : R < 2^R := Nat.lt_two_pow_self
  refine ⟨_,?_,writes_frame (s := s) (z := "Dg") (2^R) f,
    fun j hj => by rw [zero_add,writes_before _ hj]⟩
  suffices run : Runs D κ p e (restrictMask high) (Sweep.writes s "Dg" 0 f)
      (Sweep.writes s "Dg" (2^R) f) by rwa [init] at run
  refine Runs.loop (v := fun j => Sweep.writes s "Dg" j f)
    (show Size.eval κ e "F" = 2^R from room.f) ?_
  intro j hj
  let k := 2*d + if high then 0 else 1
  have hk : k < n + 2^R := by unfold k; split <;> omega
  have idx : (marker high).idx.eval κ (bindVar e "c" j) = 2^R+k := by
    cases high <;> simp [marker,Index.eval,Size.eval,bindVar,room.f,move,k]
    omega
  have im : FitsRef D κ p (bindVar e "c" j) (marker high) := by
    unfold FitsRef
    rw [idx]
    exact ⟨show 2^R+k+1 ≤ 3 * span p by omega,by decide⟩
  have fit (b : String) (hb : b ∈ localNames) :
      FitsRef D κ p (bindVar e "c" j) (cell b) := by
    simpa [FitsRef,cell,Index.eval,Size.eval,bindVar] using hj.trans_le (room.fits hb)
  have a := fit "Dg" (by decide)
  have r := Runs.sel (s := Sweep.writes s "Dg" j f) a im
    (fit (if high then "Dg" else "R") (by cases high <;> decide))
    (fit (if high then "R" else "Dg") (by cases high <;> decide))
  rw [← Sweep.writes_succ]
  have rawj := raw j hj
  rw [zero_add] at rawj
  unfold Stripes.get Stripes.set at r
  rw [idx] at r
  have val := mark.mark k hk
  cases high <;> simp only [k,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at val r
  · by_cases h : n ≤ 2*d+1 <;>
      simpa [cell,Index.eval,Size.eval,bindVar,marker,Sweep.writes_current,
        writes_other _ (by decide : "L" ≠ "Dg"),writes_other _ (by decide : "R" ≠ "Dg"),
        val,h,one,mark.zero j hj,rawj,f,mask,active,BitPlanes.plane,BitPlanes.mask,
        show 2*d+1 < n ↔ ¬ n ≤ 2*d+1 by omega] using r
  · by_cases h : n ≤ 2*d <;>
      simpa [cell,Index.eval,Size.eval,bindVar,marker,Sweep.writes_current,
        writes_other _ (by decide : "L" ≠ "Dg"),writes_other _ (by decide : "R" ≠ "Dg"),
        val,h,one,mark.zero j hj,rawj,f,mask,active,BitPlanes.plane,BitPlanes.mask] using r

def shifted (D : Dims) (d : ℕ) : Mem D := fun j => ↑(j*2^d : ℕ)

private theorem reflected (h : Sweep.Bounds D p e r R v)
    (hd : d < n) (hn : n ≤ R) (hi : i < 2^R) :
    (slice 1 (n-1+w) (shifted D d i).val : ZMod D.q) = BitPlanes.plane D (n-1-d+w) i := by
  have small : i*2^d < D.q := by
    have h1 := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos d)
    rw [← pow_add] at h1
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show R+d+1 ≤ D.K by have := h.small; omega)
    rw [pow_succ] at h2
    unfold Dims.q
    omega
  rw [shifted,BitPlanes.digit small,BitPlanes.plane,BitPlanes.mask]
  have eq := bit_high (Nat.two_pow_pos d) (show d ≤ n-1+w by omega) i
  rw [add_zero,show n-1+w-d = n-1-d+w by omega] at eq
  rw [eq]
  rfl

private theorem digits_run (h : Sweep.Bounds D p e r R v) (hd : d < n) (hn : n ≤ R)
    (stable : ∀ j < 2^R, top.eval κ (bindVar e "c" j) = n-1+w)
    (q : Has (s "Q") 0 (2^R) (shifted D d)) :
    ∃ t, Runs D κ p e (.seq [scanTo "Dg" (.digit "Q" top),scanTo "Q" (.add "Q" "Q")]) s t ∧
      Preserves s t ["Dg","Q"] ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.plane D (n-1-d+w)) ∧
      Has (t "Q") 0 (2^R) (shifted D (d+1)) := by
  let a := Sweep.writes s "Dg" (2^R) (fun j => Sweep.LaneOp.val κ e s j (.digit "Q" top))
  have ra : Runs D κ p e (scanTo "Dg" (.digit "Q" top)) s a :=
    Sweep.scan_run _ h.toRoom (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have rb := Sweep.scan_run (s := a) (κ := κ) (z := "Q") (.add "Q" "Q") h.toRoom
    (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  simp only [Has,zero_add] at q
  refine ⟨_,.cons ra (.cons rb .nil),(writes_frame _ _).chain (writes_frame _ _),?_,?_⟩
  · intro j hj
    rw [zero_add,writes_other _ (by decide)]
    unfold a
    rw [writes_before _ hj,Sweep.LaneOp.val,stable j hj,q j hj]
    exact reflected h hd hn hj
  · intro j hj
    rw [zero_add,writes_before _ hj,Sweep.LaneOp.val,show a "Q" = s "Q" from
      writes_other _ (by decide),q j hj]
    simp [shifted,pow_succ,mul_two,mul_add]

private theorem round_run (high : Bool)
    (h : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (mark : Marked s n (2^R)) (hd : d < n) (hw : w+n ≤ R)
    (move : e "mirrorBit" = d)
    (hv : target.eval κ e = d+w)
    (ht : ∀ j < 2^R, target.eval κ (bindVar e "c" j) = d+w)
    (hs : ∀ j < 2^R, top.eval κ (bindVar e "c" j) = n-1+w)
    (q : Has (s "Q") 0 (2^R) (shifted D d))
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (round high) s t ∧ Preserves s t scratch ∧
      Has (t "Q") 0 (2^R) (shifted D (d+1)) ∧
      Has (t "X") 0 (2^R) (FlatPass.rowMove (2^R) w (edge high n d) x) := by
  obtain ⟨b,rb,hb⟩ := BitPlanes.run (dst := "H") (len := "F") (bit := target)
    h.k hu h.f h.space (h.toRoom.fits (by decide)) (by decide) (by decide) ht
  obtain ⟨u,ru,fu,raw,qu⟩ := digits_run (s := b) h hd (by omega) hs
    (by rw [hb.frame _ (by decide)]; exact q)
  have f : Preserves s u scratch := (hb.frame.chain fu).more (by simp [scratch])
  obtain ⟨l,rl,fl,ml⟩ := restrict_run (κ := κ) high h.toRoom alloc (mark.keep f) hd
    (by omega) move raw
  have all := f.chain fl
  obtain ⟨t,rt,ft,out⟩ := route_run (s := l) (x := x) h.toRoom alloc (by omega) hv
    (by rw [fl _ (by decide),fu _ (by decide)]; exact hb.data) ml
    (by rw [fl _ (by decide),fu _ (by decide),hb.frame _ (by decide)]; exact input)
  refine ⟨_,.cons rb (.cons ru (.cons rl (.cons rt .nil))),
    (all.chain ft).more (by simp [scratch]),?_,?_⟩
  · rw [ft _ (by decide),fl _ (by decide)]
    exact qu
  · have lift : Linear.liftGate w (edge high n d) = ⟨d+w,mask high n w d⟩ := by
      simp only [Linear.liftGate,edge,Nat.testBit_div_two_pow]
      rfl
    rw [FlatPass.rowMove,lift]
    exact out

private theorem moves_append (F w : ℕ) (gs hs : List Gate) (b : FlatPass.State (ZMod D.q)) :
    FlatPass.exec (FlatPass.moves F w (gs ++ hs)) b =
      FlatPass.exec (FlatPass.moves F w hs) (FlatPass.exec (FlatPass.moves F w gs) b) := by
  rw [FlatPass.moves,List.map_append,FlatPass.exec_append]
  rfl

theorem sweep_run (high : Bool) (b : FlatPass.State (ZMod D.q))
    (h : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hn : e "split"+2+1 = n) (hc : e "split"+2+e "parity"+2 = w)
    (hw : w+n ≤ R) (mark : Marked s n (2^R))
    (input : Has (s "X") 0 (2^R) b.1.2) :
    ∃ t, Runs D κ p e (sweep high) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.moves (2^R) w (edges high n n)) b).1.2 := by
  have fit : 2^R < cap D p "Q" := by
    have := Nat.two_pow_pos R
    rw [cap_local (by decide)]
    omega
  obtain ⟨u,ru,fu,qu⟩ := BitPlanes.Stream.init_run (κ := κ) (len := "F") h.k hu h.f fit
  let current := fun d => (FlatPass.exec (FlatPass.moves (2^R) w (edges high n d)) b).1.2
  let I := fun d (l : Bank D) => Preserves s l scratch ∧
    Has (l "Q") 0 (2^R) (shifted D d) ∧ Has (l "X") 0 (2^R) (current d)
  have init : I 0 u := by
    refine ⟨fu.more (by simp [scratch]),?_,?_⟩
    · intro j hj
      simpa [BitPlanes.Stream.quotient,shifted] using qu j (by omega)
    · rw [fu _ (by decide)]
      exact input
  suffices result : ∃ t, Runs D κ p e (.loop "mirrorBit" rows (round high)) u t ∧ I n t by
    obtain ⟨t,rt,ft,_,out⟩ := result
    exact ⟨_,.cons ru (.cons rt .nil),ft,out⟩
  refine Runs.loop_inv (I := I) (show rows.eval κ e = n from hn) init ?_
  rintro d hd l ⟨fl,ql,xl⟩
  have unit : l "U" 0 = 1 := by rw [fl _ (by decide),hu]
  obtain ⟨t,rt,ft,qt,xt⟩ := round_run (κ := κ) high (h.bind "mirrorBit" d) alloc unit
    (mark.keep fl) hd hw (by simp [bindVar])
    (by simp [target,cols,Size.eval,bindVar,hc])
    (by intros; simp [target,cols,Size.eval,bindVar,hc])
    (by intros; simp [top,cols,Size.eval,bindVar,hc,← hn]) ql xl
  refine ⟨t,rt,fl.again ft,qt,?_⟩
  have he : edges high n (d+1) = edges high n d ++ [edge high n d] := by
    simp [edges,List.range_succ]
  unfold current
  rw [he,moves_append]
  exact xt

/-- Closed driver, with no alignment, count, scratch or padding assumptions
beyond the public bounds and the single unit word. -/
theorem runs (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (input : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.moves (2^R) (z+2+a+2)
          (mirrors (z+2+1) ((z+2+1)/2))) ((c,x),y)).1.2 := by
  let n := z+2+1
  let w := z+2+a+2
  have hn : e "split"+2+1 = n := by rw [hc.index]
  have hw : e "split"+2+e "parity"+2 = w := by rw [hc.index,hc.parity]
  have width : w+n ≤ R := by
    have := h.spare
    have := hc.ltz
    have := hc.lta
    unfold n w
    omega
  have hF : R < 2^R := Nat.lt_two_pow_self
  obtain ⟨b,rb,fb,_,mb,zb⟩ := ShiftScan.setup_run h.toRoom hu (by omega)
    (show rows.eval κ e = n from hn) (by omega) (Nat.two_pow_pos R)
  have mark : Marked b n (2^R) := ⟨mb,fun j hj => by
    simpa [BitPlanes.mask] using zb j hj⟩
  let start := ((c,x),y)
  let low := FlatPass.exec (FlatPass.moves (2^R) w (edges false n n)) start
  let mid := FlatPass.exec (FlatPass.moves (2^R) w (edges true n n)) low
  have unit : b "U" 0 = 1 := by rw [fb _ (by decide),hu]
  obtain ⟨l,rl,fl,xl⟩ := sweep_run (κ := κ) false start h alloc unit hn hw width mark
    (by rw [fb _ (by decide)]; exact input)
  obtain ⟨m,rm,fm,xm⟩ := sweep_run (κ := κ) (s := l) true low h alloc
    (by rw [fl _ (by decide),unit]) hn hw width (mark.keep fl) xl
  have f := fl.again fm
  obtain ⟨t,rt,ft,xt⟩ := sweep_run (κ := κ) (s := m) false mid h alloc
    (by rw [f _ (by decide),unit]) hn hw width (mark.keep f) xm
  refine ⟨t,.cons rb (.cons rl (.cons rm (.cons rt .nil))),
    (fb.chain (f.again ft)).more (by simp [scratch,changes]),?_⟩
  intro j hj
  have eq := schedule_at width start hj
  rw [schedule,moves_append,moves_append] at eq
  exact (xt j hj).trans eq

private theorem pull_local {gs : List Gate} (loc : ∀ g ∈ gs, FlatPass.Local n g)
    (j k : ℕ) (hk : k < 2^n) :
    FlatFFT.pull gs (j*2^n+k) = j*2^n + FlatFFT.pull gs k := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have rest : ∀ f ∈ gs, FlatPass.Local n f :=
      fun f hf => loc f (List.mem_cons_of_mem _ hf)
    have fit : FlatFFT.Fits n gs := fun f hf => (rest f hf).1
    change g.read (FlatFFT.pull gs (j*2^n+k)) = j*2^n + g.read (FlatFFT.pull gs k)
    rw [ih rest]
    exact FlatPass.read_local (loc _ (by simp)) (pull_lt fit hk) j

/-- Every parent, including any fully padded parent, keeps its own columns.
Only the n row bits of the input address are reversed. -/
theorem runs_rows (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    let n := z+2+1
    let w := z+2+a+2
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      ∀ j k i, k < 2^n → i < 2^w → (j*2^n+k)*2^w+i < 2^R →
        t "X" ((j*2^n+k)*2^w+i) = x ((j*2^n+rev n k)*2^w+i) := by
  intro n w
  have width : w+n ≤ R := by
    have := h.spare
    have := hc.ltz
    have := hc.lta
    unfold n w
    omega
  obtain ⟨t,rt,ft,out⟩ := runs (κ := κ) h hc alloc hu input (fun _ => false) x
  refine ⟨t,rt,ft,?_⟩
  intro j k i hk hi hf
  have eq := (moves_at width (mirrors_fits (by omega : 2*(n/2) ≤ n))
    (((fun _ => false),x),x) (j*2^n+k) hi hf).1
  rw [pull_local (FlatPass.mirror_local n) j k hk,mirrors_eq hk] at eq
  have hx := out _ hf
  rw [zero_add] at hx
  exact hx.trans eq

/-! ## Standalone resource accounting on the FFT arena -/

namespace Cost

def program (S z a : ℕ) : Implementation where
  name := "Row bit reversal"
  sizes := [("K",width S),("F",Sweep.total S),("split",.const z),("parity",.const a),
    ("lgF",Sweep.addrBits S),("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Mirror",["X","U"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S z a : ℕ) : (program S z a).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hS : 0 < S) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    let env := (program S z a).sizeEnv κ
    Sweep.Bounds (dims S κ) (Sweep.arena S κ) env (ringExp S κ) (Sweep.R S κ)
      (Sweep.splits S κ) ∧ Sweep.Choice env (Sweep.splits S κ) z a ∧
      2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) :=
  ⟨Sweep.Bounds.of_dims hS rfl rfl rfl rfl rfl,⟨rfl,rfl,hz,ha⟩,(Sweep.span_arena S κ).symm.le⟩

def scratchBits (S z a κ : ℕ) :=
  let g := program S z a
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U")).map fun b =>
    b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S z a κ : ℕ) :
    scratchBits S z a κ = 24 * Sweep.L S κ * (dims S κ).K := by
  let b := 3 * Sweep.L S κ * (dims S κ).K
  change b+(b+(b+(b+(b+(b+(b+(b+0))))))) = _
  unfold b
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

/-- The marker advances two words per round. The two nonlinear snapshot
offsets each incur a full buffer charge. -/
def perBit (F K n w last : Size) :=
  let choose := K+K+K+K
  let ar := K+(K+K+K)
  let dir := BitPlanes.Cost.expanded K F (n+w)
  let digit := (K+1+(last+1*last))+(K+K)
  let controls := F*(digit+moves K 2) + F*(ar+moves K 3)
  let restrict := F*(choose+moves K 3)
  let selectCost := F*(choose+moves K 4)
  let routeCost := F*K + (F*K + (selectCost + selectCost))
  let full := (3*F)*K
  (dir + (controls + (restrict + routeCost))) + (1 + 2*(2*K) + full + full)

def expanded (F K Z A : Size) :=
  let ar := K+(K+K+K)
  let init := ar + F*(ar+moves K 2)
  let n := Z+2+1
  let w := Z+2+A+2
  let pass := init + n*perBit F K n w (Z+2+w)
  ShiftScan.Cost.initial F K + (pass + (pass + pass))

theorem work_expanded (S z a : ℕ) :
    node.work (program S z a) = expanded (Sweep.total S) (width S) (.const z) (.const a) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem perBit_eval (F K n w b : Size) (κ : ℕ) :
    (perBit F K n w b).evalK κ =
      8*K.evalK κ + 1 + F.evalK κ * (68*K.evalK κ + 8 +
        2*(n.evalK κ + w.evalK κ) + 2*b.evalK κ) := by
  simp only [perBit,Size.evalK,Size.eval,moves,BitPlanes.Cost.expanded]
  ring

theorem exact_work (S z a κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let n := z+2+1
    let w := z+2+a+2
    (node.work (program S z a)).evalK κ =
      F*(15*K+2) + 3*(4*K + F*(8*K+1) +
        n*(8*K+1 + F*(68*K+8 + 2*(n+w) + 2*(z+2+w)))) := by
  rw [work_expanded]
  have hi (F K : Size) : (ShiftScan.Cost.initial F K).evalK κ = F.evalK κ * (15*K.evalK κ+2) := by
    change (F*(K+moves K 1) + (F*((K+(K+K+K))+moves K 3) + (F*K + F*K))).evalK κ = _
    simp only [Size.evalK,Size.eval,moves]
    ring
  have eval (F K Z A : Size) :
      let n := Z+2+1
      let w := Z+2+A+2
      (expanded F K Z A).evalK κ = F.evalK κ*(15*K.evalK κ+2) +
        3*(4*K.evalK κ + F.evalK κ*(8*K.evalK κ+1) +
          n.evalK κ*(8*K.evalK κ+1+F.evalK κ*(68*K.evalK κ+8+
            2*(n.evalK κ+w.evalK κ)+2*(Z.evalK κ+2+w.evalK κ)))) := by
    simp only [Size.evalK] at hi
    have hp := perBit_eval F K (Z+2+1) (Z+2+A+2) (Z+2+(Z+2+A+2)) κ
    simp only [Size.evalK,Size.eval] at hp
    simp only [expanded,Size.evalK,Size.eval,hi,hp,moves]
    ring
  exact eval _ _ _ _

theorem work_le (S κ : ℕ) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    (node.work (program S z a)).evalK κ ≤
      (46+210*(z+2+1)) * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let F := Sweep.L S κ
  let K := (dims S κ).K
  let n := z+2+1
  let w := z+2+a+2
  have hr : n+w ≤ Sweep.R S κ := by unfold n w Sweep.R; omega
  have hk : 4*Sweep.R S κ + 6 + 1 < K := Sweep.signed_room S κ
  have hf : 9 ≤ F := by
    apply le_trans (show 9 ≤ 2^6 by decide)
    exact Nat.pow_le_pow_right (by decide) (by unfold Sweep.R; omega)
  have small := Nat.mul_le_mul_right K hf
  have start := Nat.mul_le_mul_left F (show 15*K+2 ≤ 16*K by omega)
  have init : 4*K + F*(8*K+1) ≤ F*(10*K) := by
    have := Nat.mul_le_mul_left F (show 8*K+1 ≤ 9*K by omega)
    rw [show 10*K = 9*K+K by omega,Nat.mul_add F (9*K)]
    omega
  have per : 8*K+1 + F*(68*K+8+2*(n+w)+2*(z+2+w)) ≤ F*(70*K) := by
    have := Nat.mul_le_mul_left F
      (show 68*K+8+2*(n+w)+2*(z+2+w) ≤ 69*K by unfold n at *; omega)
    rw [show 70*K = 69*K+K by omega,Nat.mul_add F (69*K)]
    omega
  exact (Nat.add_le_add start (Nat.mul_le_mul_left 3
    (Nat.add_le_add init (Nat.mul_le_mul_left n per)))).trans_eq (by unfold n F K; ring)

/-- Uniform over all legal choices, including a different split at every κ. -/
def budget (S : ℕ) : Size :=
  (46+210*(Sweep.bound S+2)) * Sweep.total S * width S

theorem work_budget (S κ : ℕ) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    (node.work (program S z a)).evalK κ ≤ (budget S).evalK κ := by
  apply (work_le S κ hz ha).trans
  change _ ≤ (46+210*(Sweep.splits S κ+2))*Sweep.L S κ*(dims S κ).K
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,4⟩ := by
  have hn : IsTheta (46+210*(Sweep.bound S+2) : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.bound
    generalize addr S = m
    cases m <;> apply Size.order_sound <;> rfl
  exact (hn.mul (Sweep.memory_order S)).congr fun _ => (Nat.mul_assoc _ _ _).symm

/-- The largest legal split attains the envelope's order for either parity. -/
theorem full_order (S : ℕ) (ha : a < 2) :
    IsTheta (fun κ => (node.work (program S (Sweep.splits S κ-1) a)).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  have hz : Sweep.splits S κ-1 < Sweep.splits S κ := by unfold Sweep.splits; omega
  obtain ⟨upper,lower⟩ := h κ hκ
  constructor
  · exact (work_budget S κ hz ha).trans (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [exact_work]
    change (46+210*(Sweep.splits S κ+2))*Sweep.L S κ*(dims S κ).K ≤ _
    rw [show Sweep.splits S κ+2 = (Sweep.splits S κ-1)+2+1 by omega]
    generalize Sweep.splits S κ-1 = z
    generalize Sweep.L S κ = f
    generalize (dims S κ).K = m
    ring_nf
    omega

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.MirrorScan
