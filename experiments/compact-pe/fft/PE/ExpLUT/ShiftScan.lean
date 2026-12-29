import PE.ExpLUT.FlatTree
import PE.ExpLUT.FlatFFT
import PE.ExpLUT.BitPlanes
import PE.ExpLUT.BitStage
import PE.ExpLUT.FFTScan
import PE.ExpLUT.RotatePlanes
import PE.ExpLUT.FFTShape

/-!
# Forward twiddle by increasing address bits

L contains F ones, w zeros and another F ones. At column bit j,
L[F+h+j] enables address bit h+j. This avoids subtraction in Size.
The direct bank holds the enabled row bit until the snapshot reuses it.
R holds the borrow, H the direction, and Dg the mask.
The stage uses two snapshots, leaving the partner bank intact.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.ShiftScan

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Room scanTo)
open RotatePlanes (Plane stream)
open CoeffFFT (tab_at)

variable {D : Dims} {κ R w h j : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {W H : Size}

def changes := ["X","B","H","Dg","direct","wrap","digitBit","L","R"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,localNames]

/-- Before the cutoff, both the mask and the next borrow are zero. -/
def source (w h j : ℕ) : Plane :=
  fun i => if w ≤ h+j then i.testBit (h+j) else false

def gate (w h j : ℕ) (c : Plane) : Plane :=
  fun i => source w h j i ^^ c i

def borrow (w h j : ℕ) (c : Plane) : Plane :=
  fun i => if gate w h j c i then !(i.testBit j) else source w h j i

def state (w h F : ℕ) (x : Mem D) (j : ℕ) :=
  stream w F (w-h) 0 false 0 x (j-(w-h))

private theorem mux (b a g : Bool) :
    (if g then !b else a) = (a ^^ (g && ((!b) ^^ a))) := by
  cases g <;> cases a <;> cases b <;> rfl

theorem transition (hw : h ≤ w) (x : Mem D) (i : ℕ) (hi : i < 2^R) :
    let v := state w h (2^R) x j
    let u := state w h (2^R) x (j+1)
    u.1 i = borrow w h j v.1 i ∧
    u.2 i = BitStage.stage .route j (gate w h j v.1) v.2 i := by
  dsimp only [state]
  by_cases he : w ≤ h+j
  · have hj' : w-h+(j-(w-h)) = j := by omega
    have hr : j-(w-h)+0+w = h+j := by omega
    rw [show j+1-(w-h) = j-(w-h)+1 by omega, RotatePlanes.stream_succ]
    simp only [RotatePlanes.tick, hj', hr, borrow, gate, source, ite_eq_left he, mux, BitStage.stage_route,
      RotatePlanes.scan, RotatePlanes.save, RotatePlanes.bit, RotatePlanes.columnBit,
      RotatePlanes.andP, RotatePlanes.xorP, Bool.false_eq_true, ite_false, tab_at _ _ hi, and_self]
  · rw [show j+1-(w-h) = 0 by omega, show j-(w-h) = 0 by omega]
    simp [stream, RotatePlanes.schedule, borrow, gate, source, he, BitStage.stage_route]

def Marker (s : Bank D) (w F : ℕ) : Prop :=
  ∀ k < w+F, s "L" (F+k) = if w ≤ k then 1 else 0

private theorem one_ne (D : Dims) : (1 : ZMod D.q) ≠ 0 := by
  intro he
  have h := BitPlanes.canonical D (fun _ => true) 0
  simp [BitPlanes.mask, he] at h

variable {F : ℕ}

theorem enable_run (room : Room D p e F) (fit : F+w+F ≤ 3 * span p)
    (mark : Marker s w F) (lt : h+j < w+F) (move : e "moveBit" = j)
    (stable : ∀ i < F, H.eval κ (bindVar e "c" i) = h)
    (raw : Has (s "direct") 0 F (BitPlanes.plane D (h+j))) :
    Runs D κ p e (enable H) s
      (Sweep.writes s "direct" F (BitPlanes.mask D (source w h j))) := by
  let v := BitPlanes.mask D (source w h j)
  have start : Sweep.writes s "direct" 0 v = s := by simp [Sweep.writes]
  suffices r : Runs D κ p e (enable H) (Sweep.writes s "direct" 0 v)
      (Sweep.writes s "direct" F v) by rwa [start] at r
  refine Runs.loop (v := fun i => Sweep.writes s "direct" i v)
    (show Size.eval κ e "F" = F from room.f) ?_
  intro i hi
  have idx : (flag H).idx.eval κ (bindVar e "c" i) = F+(h+j) := by
    simp [flag,cell,Index.eval,Size.eval,stable i hi,bindVar,move,room.f,add_assoc]
  have pos : (cell "direct").idx.eval κ (bindVar e "c" i) = i := by
    simp [cell,Index.eval,Size.eval,bindVar]
  have q : FitsRef D κ p (bindVar e "c" i) (cell "direct") := by
    unfold FitsRef
    rw [pos]
    exact ⟨hi.trans_le room.capacity,by decide⟩
  have f : FitsRef D κ p (bindVar e "c" i) (flag H) := by
    unfold FitsRef
    rw [idx]
    exact ⟨show F+(h+j)+1 ≤ 3 * span p by omega,by decide⟩
  have r := Runs.sel (s := Sweep.writes s "direct" i v) q f q f
  rw [Stripes.set, Stripes.get, Stripes.get, pos, idx] at r
  change Runs _ _ _ _ _ _ (put _ "direct" i
    (if Sweep.writes s "direct" i v "L" (F+(h+j)) = 0 then
      Sweep.writes s "direct" i v "L" (F+(h+j)) else Sweep.writes s "direct" i v "direct" i)) at r
  rw [Sweep.writes_current, Sweep.writes_other _ (by decide), mark _ lt] at r
  rw [← Sweep.writes_succ]
  have ri := raw i hi
  rw [zero_add] at ri
  by_cases he : w ≤ h+j <;>
    simpa [v,BitPlanes.plane,BitPlanes.mask,source,he,one_ne D,ri] using r

def Units (s : Bank D) (F : ℕ) : Prop := ∀ i < F, s "L" i = 1

theorem setup_run (room : Room D p e F) (hu : s "U" 0 = 1)
    (fit : F+w+F ≤ 3 * span p) (hw : W.eval κ e = w) (hwf : w ≤ F) (hf : 0 < F) :
    ∃ t, Runs D κ p e (setup W) s t ∧ Preserves s t ["R","L"] ∧
      Units t F ∧ Marker t w F ∧ Has (t "R") 0 F (BitPlanes.mask D (fun _ => false)) := by
  let a := Sweep.writes s "L" F (fun _ => s "U" 0)
  let b := Sweep.writes a "R" F (fun i => a "L" i - a "L" i)
  let c := writeRange b "L" F F (b "R")
  let d := writeRange c "L" (F+w) F (c "L")
  have ra : Runs D κ p e (scanTo "L" .unit) s a :=
    Sweep.scan_run _ room (by decide) (by decide) (by simp [Sweep.LaneOp.sources])
  have rb : Runs D κ p e (scanTo "R" (.sub "L" "L")) a b :=
    Sweep.scan_run _ room (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have hr : FitsRef D κ p e (ptr "R") F :=
    ⟨by rw [show (ptr "R").idx.eval κ e = 0 from rfl,zero_add]; exact room.capacity,hf⟩
  have hv : FitsRef D κ p e (ptr "L") F :=
    ⟨by rw [show (ptr "L").idx.eval κ e = 0 from rfl,zero_add]; exact room.capacity,hf⟩
  have hl : FitsRef D κ p e (ptr "L" "F") F := by
    refine ⟨?_,hf⟩
    change e "F" + 0 + F ≤ 3 * span p
    rw [room.f]
    omega
  have hl' : FitsRef D κ p e (ptr "L" (.add "F" W)) F := by
    refine ⟨?_,hf⟩
    change e "F" + W.eval κ e + 0 + F ≤ 3 * span p
    rwa [hw,room.f,add_zero]
  have rc : Runs D κ p e (.copy (ptr "L" "F") (ptr "R") "F") b c := by
    simpa [c,ptr,Index.eval,Size.eval,room.f] using Runs.copy (s := b) (sz := "F") room.f hl hr
  have rd : Runs D κ p e (.copy (ptr "L" (.add "F" W)) (ptr "L") "F") c d := by
    simpa [d,ptr,Index.eval,Size.eval,room.f,hw] using Runs.copy (s := c) (sz := "F") room.f hl' hv
  have hc (i : ℕ) (hi : i < F) : c "L" i = 1 := by
    simp [c,b,a,writeRange,Sweep.writes,hi,hu,show ¬ F ≤ i by omega]
  refine ⟨d,.cons ra (.cons rb (.cons rc (.cons rd .nil))),?_,?_,?_,?_⟩
  · intro x hx
    simp at hx
    simp [d,c,b,a,writeRange,Sweep.writes,hx]
  · intro i hi
    simp [d,writeRange,show ¬ F+w ≤ i by omega,hc i hi]
  · intro i hi
    by_cases he : w ≤ i
    · have ha : F+i < F+w+F := by omega
      simp [d,writeRange,he,ha,hc _ (show F+i-(F+w) < F by omega)]
    · simp [d,c,b,writeRange,Sweep.writes,he,show i < F by omega]
  · intro i hi
    simp [d,c,b,writeRange,Sweep.writes,hi,BitPlanes.mask]

private theorem as_bit {f : Plane} {v : Mem D}
    (hv : Has v 0 F (BitPlanes.mask D f)) :
    Has v 0 F (fun i => BitStage.bit (f i)) := by
  intro i hi
  rw [hv i hi, BitPlanes.mask]
  cases he : f i <;> simp [BitStage.bit,he]

private theorem borrow_run {c : Plane} (room : Room D p e F) (ones : Units s F)
    (dir : Has (s "H") 0 F (BitPlanes.plane D j))
    (row : Has (s "direct") 0 F (BitPlanes.mask D (source w h j)))
    (mask : Has (s "Dg") 0 F (BitPlanes.mask D (gate w h j c))) :
    ∃ t, Runs D κ p e (.seq [scanTo "R" (.sub "L" "H"),
        scanTo "R" (.choose "Dg" "R" "direct")]) s t ∧
      Preserves s t ["R"] ∧ Has (t "R") 0 F (BitPlanes.mask D (borrow w h j c)) := by
  have r := Sweep.scan_run (κ := κ) (s := s) (z := "R") (.sub "L" "H") room
    (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  let a := Sweep.writes s "R" F (fun i => s "L" i - s "H" i)
  have r' := Sweep.scan_run (κ := κ) (s := a) (z := "R") (.choose "Dg" "R" "direct") room
    (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  refine ⟨_,.cons r (.cons r' .nil),(Sweep.writes_frame _ _).again (Sweep.writes_frame _ _),?_⟩
  intro i hi
  simp only [Has,Nat.zero_add] at dir row mask
  rw [zero_add,Sweep.writes_before _ hi]
  simp only [Sweep.LaneOp.val,a,Sweep.writes_before _ hi,
    Sweep.writes_other _ (by decide : "Dg" ≠ "R"),
    Sweep.writes_other _ (by decide : "direct" ≠ "R"), ones i hi,mask i hi,row i hi,dir i hi]
  cases hg : gate w h j c i <;> cases hb : i.testBit j <;>
    simp [borrow,BitPlanes.plane,BitPlanes.mask,hg,hb,one_ne D]

def modified := ["B","H","direct","Dg","R"]

theorem controls_run {c : Plane} (room : Room D p e F) (fit : F+w+F ≤ 3 * span p)
    (hq : F < D.q) (hu : s "U" 0 = 1) (ones : Units s F)
    (mark : Marker s w F) (lt : h+j < w+F) (move : e "moveBit" = j)
    (stable : ∀ i < F, H.eval κ (bindVar e "c" i) = h)
    (carry : Has (s "R") 0 F (BitPlanes.mask D c)) :
    ∃ t, Runs D κ p e (controls H) s t ∧ Preserves s t modified ∧
      Has (t "H") 0 F (BitPlanes.plane D j) ∧
      Has (t "Dg") 0 F (BitPlanes.mask D (gate w h j c)) ∧
      Has (t "R") 0 F (BitPlanes.mask D (borrow w h j c)) := by
  have len : Size.eval κ e "F" = F := room.f
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (bit := "moveBit") (d := j)
    room.k hu len hq (room.fits (by decide)) (by decide) (by decide)
    (by intros; simp [Size.eval,bindVar,move])
  obtain ⟨b,rb,hb⟩ := BitPlanes.run (dst := "direct") (bit := H+"moveBit") (d := h+j)
    room.k (show a "U" 0 = 1 by rw [ha.frame _ (by decide),hu]) len hq
    (room.fits (by decide)) (by decide) (by decide)
    (by intro i hi; simp [Size.eval,stable i hi,bindVar,move])
  have fr := ha.frame.chain hb.frame
  have mb : Marker b w F := by unfold Marker; rw [fr "L" (by decide)]; exact mark
  have rc := enable_run room fit mb lt move stable hb.data
  let u := Sweep.writes b "direct" F (BitPlanes.mask D (source w h j))
  have fu : Preserves s u (["B","H"] ++ ["B","direct"] ++ ["direct"]) :=
    fr.chain (Sweep.writes_frame _ _)
  have qu : Has (u "direct") 0 F (BitPlanes.mask D (source w h j)) := by
    intro i hi
    rw [zero_add]
    exact Sweep.writes_before _ hi
  have cu : Has (u "R") 0 F (BitPlanes.mask D c) := by rw [fu _ (by decide)]; exact carry
  obtain ⟨v,rv,fv,g,_⟩ := BitPlanes.Gate.run (z := "Dg") .parity room.k len
    (room.fits (by decide)) (room.fits (by decide)) (room.fits (by decide)) qu cu
  have all := fu.chain fv
  have dir : Has (v "H") 0 F (BitPlanes.plane D j) := by
    rw [fv _ (by decide), show u "H" = b "H" from Sweep.writes_other _ (by decide),
      hb.frame _ (by decide)]
    exact ha.data
  have row : Has (v "direct") 0 F (BitPlanes.mask D (source w h j)) := by
    rw [fv _ (by decide)]; exact qu
  have unit : Units v F := by unfold Units; rw [all _ (by decide)]; exact ones
  have mask : Has (v "Dg") 0 F (BitPlanes.mask D (gate w h j c)) := g
  obtain ⟨t,rt,ft,out⟩ := borrow_run room unit dir row mask
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rv rt))), (all.chain ft).more ?_,?_,?_,out⟩
  · simp [modified]
  · rw [ft _ (by decide)]; exact dir
  · rw [ft _ (by decide)]; exact mask

/-- The height expression may reference enclosing loops, but its value
must survive binding the column bit and the cell index. -/
structure Ready (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (W H : Size) (R w h : ℕ) : Prop where
  room : Room D p e (2^R)
  alloc : 2^R ≤ span p
  small : 2^R < D.q
  width : W.eval κ e = w
  height : ∀ j < w, ∀ i < 2^R, H.eval κ (bindVar (bindVar e "moveBit" j) "c" i) = h
  le : h ≤ w
  fits : w ≤ R

structure Result (s t : Bank D) (F : ℕ) (y : Mem D) : Prop where
  frame : Preserves s t changes
  out : Has (t "X") 0 F y
  tail : ∀ i, F ≤ i → t "X" i = s "X" i

private structure Progress (s t : Bank D) (w h F : ℕ) (x : Mem D) (j : ℕ) : Prop
    extends Result s t F (state w h F x j).2 where
  ones : Units t F
  mark : Marker t w F
  carry : Has (t "R") 0 F (BitPlanes.mask D (state w h F x j).1)

variable {x : Mem D}

private theorem advance (a : Ready D κ p e W H R w h) (hu : s "U" 0 = 1)
    (hj : j < w) (v : Progress s t w h (2^R) x j) :
    ∃ u, Runs D κ p (bindVar e "moveBit" j) (round H) t u ∧
      Progress s u w h (2^R) x (j+1) := by
  have hjR := hj.trans_le a.fits
  have wh := a.le
  have hr := a.fits
  have hF : R < 2^R := Nat.lt_two_pow_self
  have hf := a.alloc
  have room := a.room.bind "moveBit" j
  have move : bindVar e "moveBit" j "moveBit" = j := by simp [bindVar]
  have unit : t "U" 0 = 1 := by rw [v.frame _ (by decide),hu]
  obtain ⟨b,rb,fb,dir,mask,carry⟩ := controls_run room (by omega) a.small unit
    v.ones v.mark (by omega) move (a.height j hj) v.carry
  have ok : BitStage.Ready D p (bindVar e "moveBit" j) R j := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hjR
    exact ⟨room.k,room.f,move,hjR,by omega⟩
  have input : Has (b "X") 0 (2^R) (state w h (2^R) x j).2 := by
    rw [fb _ (by decide)]
    exact v.out
  obtain ⟨u,ru,out⟩ := BitStage.runs (κ := κ) .route ok input
    (as_bit (f := fun i => i.testBit j) dir) (as_bit mask)
  have fr := fb.chain out.frame
  refine ⟨u,.cons rb (.cons ru .nil),⟨v.frame.again (fr.more ?_),?_,?_⟩,?_,?_,?_⟩
  · simp [modified,BitStage.changes,changes]
  · intro i hi
    rw [out.out i hi]
    exact (transition a.le x i hi).2.symm
  · intro i hi
    rw [out.tail i hi,fb _ (by decide),v.tail i hi]
  · unfold Units
    rw [fr _ (by decide)]
    exact v.ones
  · unfold Marker
    rw [fr _ (by decide)]
    exact v.mark
  · intro i hi
    rw [out.frame _ (by decide),carry i hi,BitPlanes.mask,BitPlanes.mask,(transition a.le x i hi).1]

theorem runs (a : Ready D κ p e W H R w h) (hu : s "U" 0 = 1)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node W H) s t ∧
      Result s t (2^R) (stream w (2^R) (w-h) 0 false 0 x h).2 := by
  have wf := a.fits.trans (Nat.lt_two_pow_self (n := R)).le
  have hf := a.alloc
  obtain ⟨b,rb,fb,ones,mark,c⟩ := setup_run a.room hu (by omega) a.width wf (Nat.two_pow_pos R)
  have init : Progress s b w h (2^R) x 0 := by
    refine ⟨⟨fb.more (by simp [changes]),?_,?_⟩,ones,mark,?_⟩
    · rw [fb _ (by decide)]
      simpa [state,stream,RotatePlanes.schedule] using input
    · intro i _
      rw [fb _ (by decide)]
    · simpa [state,stream,RotatePlanes.schedule] using c
  obtain ⟨u,ru,out⟩ := Runs.loop_inv (I := fun j t => Progress s t w h (2^R) x j)
    a.width init (fun j hj _ v => advance a hu hj v)
  refine ⟨u,.cons rb (.cons ru .nil),?_⟩
  have he : w-(w-h) = h := by have := a.le; omega
  simpa only [state,he] using out.toResult

/-- A single run serves every row and every parent in the full bank.
The FFT plan is independent of the scratch arena p. -/
theorem runs_has (a : Ready D κ p e W H R w h) (hu : s "U" 0 = 1)
    (plan : Plan) (hp : plan.P = 2^w) {stride : ℕ} (hs : stride * 2^h = plan.T) :
    ∃ t, Runs D κ p e (node W H) s t ∧ Preserves s t changes ∧
      (∀ i, 2^R ≤ i → t "X" i = s "X" i) ∧
      ∀ r < 2^(R-w), ∀ v : Mem D, Has (s "X") (r*2^w) plan.P v →
        Has (t "X") (r*2^w) plan.P (rotate plan false (stride * RotatePlanes.field 0 h r) v) := by
  obtain ⟨t,rt,out⟩ := runs a hu (x := s "X") (by intro i _; rw [zero_add])
  refine ⟨t,rt,out.frame,out.tail,?_⟩
  intro r hr v hv i hi
  have len : 2^(R-w)*2^w = 2^R := by rw [← pow_add,Nat.sub_add_cancel a.fits]
  have hn : r*2^w+i < 2^R := by
    have := Nat.mul_le_mul_right (2^w) hr
    rw [Nat.succ_mul,len] at this
    omega
  have eq := out.out _ hn
  rw [zero_add] at eq
  have spec := RotatePlanes.stream_has w plan hp hs 0 hr false 0 hv i hi
  rw [len] at spec
  exact eq.trans spec

/-- The parent bits disappear from the twiddle. The number of parents
can be zero and need not be a power of two. -/
theorem runs_grid {k : ℕ} (a : Ready D κ p e W H R w (k+1)) (hu : s "U" 0 = 1)
    (g : FlatTree.Shape) (hp : g.p.P = 2^w) (hk : k < g.p.l+1)
    (fit : 8*g.cells ≤ 2^R) :
    ∃ t, Runs D κ p e (node W H) s t ∧ Preserves s t changes ∧
      (∀ i, 2^R ≤ i → t "X" i = s "X" i) ∧
      ∀ f, FlatTree.Grid.Holds D g (s "X") f →
        FlatTree.Grid.Holds D g (t "X") (fun j r =>
          rotate g.p false (FlatFFT.twiddle (g.p.l+1) 1 k r) (f j r)) := by
  let stride := 1 * 2^(g.p.l+1-(k+1))
  have hs : stride * 2^(k+1) = g.p.T := by
    unfold stride
    rw [one_mul,← pow_add,Nat.sub_add_cancel hk,g.p.T_eq]
  obtain ⟨t,rt,fr,tail,rows⟩ := runs_has a hu g.p hp hs
  refine ⟨t,rt,fr,tail,?_⟩
  intro f input j hj r hr i hi
  have count : g.count*g.p.T ≤ 2^(R-w) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos w)
    rw [← pow_add,Nat.sub_add_cancel a.fits,← hp,mul_assoc,g.grid]
    exact fit
  have ix := (FlatTree.addr_lt hj hr).trans_le count
  have src : Has (s "X") ((j*g.p.T+r)*2^w) g.p.P (f j r) := by
    rw [← hp]
    exact input j hj r hr
  have eq := rows _ ix _ src i hi
  have field : RotatePlanes.field 0 (k+1) (j*g.p.T+r) = r % 2^(k+1) := by
    unfold RotatePlanes.field
    rw [pow_zero,Nat.div_one,← Nat.mod_mod_of_dvd _ (show 2^(k+1) ∣ g.p.T by
      rw [← hs]; exact dvd_mul_left _ _),Nat.mul_comm j,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  rw [field,← hp] at eq
  exact eq

/-- Ready to use inside loops binding beta, parity and level. The caller
supplies beta itself (including the minimum block exponent). -/
def tierNode := node (.add (.add "beta" "parity") 2) (.add "level" 1)

theorem tier_runs (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (hu : s "U" 0 = 1)
    (g : FlatTree.Shape) (shape : g.e = 2*e "beta" + e "parity")
    (parity : e "parity" < 2) (level : e "level" < e "beta"+1)
    (width : g.e+3 ≤ R) (fit : 8*g.cells ≤ 2^R) :
    ∃ t, Runs D κ p e tierNode s t ∧ Preserves s t changes ∧
      (∀ i, 2^R ≤ i → t "X" i = s "X" i) ∧
      ∀ f, FlatTree.Grid.Holds D g (s "X") f →
        FlatTree.Grid.Holds D g (t "X") (fun j r =>
          rotate g.p false (FlatFFT.twiddle (e "beta"+1) 1 (e "level") r) (f j r)) := by
  have beta : g.p.l = e "beta" := by change g.e/2 = _; omega
  have hp : g.p.P = 2^(e "beta"+e "parity"+2) := by
    unfold FlatTree.Shape.p
    rw [RotatePlanes.plan_width]
    congr 1
    unfold CoeffFFT.nextExp
    omega
  unfold tierNode
  rw [← beta]
  apply runs_grid (k := e "level") _ hu g hp (by omega) fit
  exact ⟨room,alloc,small,rfl,fun _ _ _ _ => rfl,by omega,by omega⟩

/-! ## Standalone circuit on the FFTShape arena -/

namespace Cost

def scan := node "w" "h"

def program (S w h : ℕ) : Implementation where
  name := "Forward row rotation"
  sizes := [("K",width S),("F",Sweep.total S),("w",.const w),("h",.const h)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Shift",["X","U"],["X"],scan⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S w h : ℕ) : (program S w h).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready (S κ : ℕ) (hw : h ≤ w) (hr : w ≤ Sweep.R S κ) :
    Ready (dims S κ) κ (Sweep.arena S κ) ((program S w h).sizeEnv κ)
      "w" "h" (Sweep.R S κ) w h := by
  have hf : 2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) := (Sweep.span_arena S κ).symm.le
  exact ⟨⟨rfl,rfl,by omega⟩,hf,Sweep.fits_q S κ,rfl,fun _ _ _ _ => rfl,hw,hr⟩

/-- Exclude the two caller banks U and X from the allocation. -/
def scratchBits (S w h κ : ℕ) :=
  let g := program S w h
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U")).map fun b =>
    b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S w h κ : ℕ) :
    scratchBits S w h κ = 24 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+(a+0))))))) = _
  unfold a
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def initial (F K : Size) :=
  let ar := K+(K+K+K)
  F*(K+moves K 1) + (F*(ar+moves K 3) + (F*K + F*K))

/-- The outer loop charges both marker references at unit stride and
three nonlinear references at full buffer length. -/
def perBit (F K w h : Size) :=
  let choose := K+K+K+K
  let ar := K+(K+K+K)
  let row := BitPlanes.Cost.expanded K F (h+w)
  let col := BitPlanes.Cost.expanded K F w
  let restrict := F*(choose+moves K 2)
  let parity := BitPlanes.Gate.expanded K F .parity
  let update := F*(ar+moves K 3) + F*(choose+moves K 4)
  let ctrl := col + (row + (restrict + (parity + update)))
  let full := (3*F)*K
  let glue := moves K 2 + full + full + full
  (ctrl + BitStage.expanded .route F K) + glue

def expanded (F K w h : Size) :=
  Size.plus (initial F K) (Size.times w (perBit F K w h))

theorem work_expanded (S w h : ℕ) :
    scan.work (program S w h) = expanded (Sweep.total S) (width S) (.const w) (.const h) := by
  rcases w with _|_|w <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem perBit_eval (F K w h : Size) (κ : ℕ) :
    (perBit F K w h).evalK κ =
      12*K.evalK κ + 1 + F.evalK κ * (116*K.evalK κ + 10 + 4*w.evalK κ + 2*h.evalK κ) := by
  have par : BitPlanes.Gate.expanded K F .parity =
      F * (((K+(K+K+K))+((K+1+(0+1*0))+(K+K))) + moves K 5) := rfl
  unfold perBit
  dsimp only
  rw [par]
  have stage := BitStage.expanded_eval .route F K κ
  simp only [Size.evalK] at stage
  simp only [Size.evalK,Size.eval,stage,BitStage.factor,moves,BitPlanes.Cost.expanded]
  ring

private theorem expanded_eval (F K : Size) (w h κ : ℕ) :
    (expanded F K (.const w) (.const h)).evalK κ =
      (initial F K).evalK κ + w * (perBit F K (.const w) (.const h)).evalK κ := by
  rcases w with _|_|w
  · rw [zero_mul,add_zero]; rfl
  · rw [zero_add,one_mul]; rfl
  · rfl

/-- Exact work in the checker model, including movement and both loop counters. -/
theorem exact_work (S w h κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    (scan.work (program S w h)).evalK κ =
      F*(15*K+2) + w*(12*K+1+F*(116*K+10+4*w+2*h)) := by
  rw [work_expanded,expanded_eval,perBit_eval]
  have hi (F K : Size) : (initial F K).evalK κ = F.evalK κ * (15*K.evalK κ+2) := by
    simp only [initial,Size.evalK,Size.eval,moves]
    ring
  rw [hi]
  rfl

theorem work_le (S κ : ℕ) (hw : h ≤ w) (hr : w ≤ Sweep.R S κ) :
    (scan.work (program S w h)).evalK κ ≤
      (16 + 140*w) * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  have hk : 4*Sweep.R S κ + 6 + 1 < K := Sweep.signed_room S κ
  have hf : 1 ≤ F := Nat.two_pow_pos _
  have start := Nat.mul_le_mul_left F (show 15*K+2 ≤ 16*K by omega)
  have outer := Nat.mul_le_mul_right (12*K+1) hf
  have inner := Nat.mul_le_mul_left F (show 12*K+1+(116*K+10+4*w+2*h) ≤ 140*K by omega)
  have per : 12*K+1+F*(116*K+10+4*w+2*h) ≤ F*(140*K) := by
    rw [Nat.mul_add] at inner
    omega
  exact (Nat.add_le_add start (Nat.mul_le_mul_left w per)).trans_eq (by unfold F K; ring)

/-- A uniform envelope permitting a different valid butterfly at every κ. -/
def budget (S : ℕ) : Size :=
  (16 + 140*Sweep.addrBits S) * Sweep.total S * width S

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,4⟩ := by
  have hn : IsTheta (16 + 140*Sweep.addrBits S : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.addrBits Sweep.bound
    generalize addr S = n
    cases n <;> apply Size.order_sound <;> rfl
  exact (hn.mul (Sweep.memory_order S)).congr fun _ => (Nat.mul_assoc _ _ _).symm

theorem work_budget (S κ : ℕ) (hw : h ≤ w) (hr : w ≤ Sweep.R S κ) :
    (scan.work (program S w h)).evalK κ ≤ (budget S).evalK κ :=
  (work_le S κ hw hr).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 140 hr) 16)))

/-- The budget has tight order when the column field uses the full
address width. The height is still allowed to vary with κ. -/
theorem full_order (S : ℕ) (height : ℕ → ℕ) (hh : ∀ κ, height κ ≤ Sweep.R S κ) :
    IsTheta (fun κ =>
      (scan.work (program S (Sweep.R S κ) (height κ))).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨upper,lower⟩ := h κ hκ
  constructor
  · exact (work_budget S κ (hh κ) le_rfl).trans
      (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [exact_work]
    change (16 + 140*Sweep.R S κ) * Sweep.L S κ * (dims S κ).K ≤ _
    generalize Sweep.R S κ = r
    generalize Sweep.L S κ = f
    generalize (dims S κ).K = m
    generalize height κ = z
    ring_nf
    omega

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.ShiftScan
