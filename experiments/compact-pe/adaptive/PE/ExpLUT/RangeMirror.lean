import PE.ExpLUT.MirrorScan
import PE.ExpLUT.FFTClock

/-!
# Reverse the physical address field [l,h)

Scan target bits d from 0 to h-1. The address stream is doubled before
reading digit l+h, so the control is bit l+h-1-d. One threshold at l+h
tests both the lower endpoint (h+d) and the midpoint (2*d or 2*d+1).
The two halves exclude any central bit. Three XOR sweeps exchange the
pairs. Only the proofs compute a difference or divide by two.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.RangeMirror
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatFFT
open Sweep (scanTo writes_before writes_other writes_frame)
open Sweep.Router (At high_bound active_one)
open MirrorScan (shifted Marked scratch)

variable {D : Dims} {κ R l h d r v i : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D} {L H : Size}

/-- The sizes are public and insensitive to both loop binders. -/
structure Endpoint (κ : ℕ) (e : Env) (A : Size) (a : ℕ) : Prop where
  val : A.eval κ e = a
  step : ∀ d, At κ (bindVar e "mirrorBit" d) A a

theorem Endpoint.inc (lo : Endpoint κ e L l) (k : ℕ) :
    Endpoint κ e (L + .const k) (l+k) :=
  ⟨by simp [Size.eval,lo.val],fun j => (lo.step j).inc k⟩

theorem Endpoint.arena (b : Sweep.Bounds D p e r R v) : Endpoint κ e "lgF" R := by
  refine ⟨b.address,fun j => ⟨?_,?_⟩⟩
  · simp [Size.eval,bindVar,b.address]
  · intro i
    simp [Size.eval,bindVar,b.address]

def changes := ["L","R","B","H","Dg","Q","X","direct","wrap"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

def active (high : Bool) (l h d : ℕ) : Bool :=
  decide (l ≤ d) && MirrorScan.active high (l+h) d

def edge (high : Bool) (l h d : ℕ) : Gate :=
  ⟨d, fun j => active high l h d && j.testBit (l+h-1-d)⟩

def edges (high : Bool) (l h n : ℕ) := (List.range n).map (edge high l h)

def schedule (l h : ℕ) :=
  edges false l h h ++ edges true l h h ++ edges false l h h

def address (l h j : ℕ) := FlatFFT.pull (schedule l h) j

theorem schedule_length (l h : ℕ) : (schedule l h).length = 3*h := by
  simp [schedule,edges]
  omega

theorem address_lt (hr : h ≤ R) (hi : i < 2^R) : address l h i < 2^R := by
  apply pull_lt _ hi
  intro g hg
  simp only [schedule,List.mem_append,edges,List.mem_map,List.mem_range] at hg
  rcases hg with ((⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩) <;> exact hk.trans_le hr

private theorem half_bit (high : Bool) (l h n i j : ℕ) :
    (FlatFFT.pull (edges high l h n) j).testBit i =
      if i < n ∧ active high l h i then j.testBit i ^^ j.testBit (l+h-1-i)
      else j.testBit i := by
  induction n generalizing j with
  | zero => simp [edges, FlatFFT.pull]
  | succ n ih =>
    have step : FlatFFT.pull (edges high l h (n+1)) j =
        FlatFFT.pull (edges high l h n) ((edge high l h n).read j) := by
      simp [edges, List.range_succ, FlatFFT.pull]
    rw [step, ih, Gate.bit_read, Gate.bit_read]
    simp only [edge]
    by_cases he : i = n
    · subst i
      cases ha : active high l h n <;> simp
    · simp only [he, ite_false, show i < n+1 ↔ i < n by omega]
      split
      · rename_i ha
        by_cases hh : active high l h n = true
        · have hn : l+h-1-i ≠ n := by
            cases high <;> simp [active,MirrorScan.active] at ha hh <;> omega
          simp only [hn, ite_false]
        · simp [hh]
      · rfl

def reflect (l h k : ℕ) := if l ≤ k ∧ k < h then l+h-1-k else k

theorem address_bit (l h j k : ℕ) :
    (address l h j).testBit k = j.testBit (reflect l h k) := by
  have comp : address l h j = FlatFFT.pull (edges false l h h)
      (FlatFFT.pull (edges true l h h) (FlatFFT.pull (edges false l h h) j)) := by
    simp [address,schedule,FlatFFT.pull]
  rw [comp]
  by_cases inRange : l ≤ k ∧ k < h
  · have hk := inRange.2
    have hl := inRange.1
    have hm : l+h-1-k < h := by omega
    have hn : l ≤ l+h-1-k := by omega
    have he : l+h-1-(l+h-1-k) = k := by omega
    rw [reflect,ite_eq_left inRange]
    simp only [half_bit,hk,hm,he,true_and,
      active,MirrorScan.active,decide_eq_true hl,decide_eq_true hn,Bool.true_and,
      Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq]
    rcases lt_trichotomy k (l+h-1-k) with a | a | a
    · simp [show 2*k+1 < l+h by omega, show ¬ l+h ≤ 2*k by omega,
        show l+h ≤ 2*(l+h-1-k) by omega, show ¬ 2*(l+h-1-k)+1 < l+h by omega]
    · simp [show ¬ 2*k+1 < l+h by omega, show ¬ l+h ≤ 2*k by omega, ← a]
    · simp [show ¬ 2*k+1 < l+h by omega, show l+h ≤ 2*k by omega,
        show 2*(l+h-1-k)+1 < l+h by omega]
      cases j.testBit k <;> cases j.testBit (l+h-1-k) <;> rfl
  · rw [reflect,ite_eq_right inRange]
    by_cases hk : k < h
    · simp [half_bit,active,show ¬ l ≤ k by omega]
    · simp [half_bit,hk]

theorem address_involutive (l h : ℕ) : Function.Involutive (address l h) := by
  intro j
  apply Nat.eq_of_testBit_eq
  intro k
  rw [address_bit,address_bit]
  congr 1
  unfold reflect
  split_ifs <;> omega

private theorem flag_run (high : Bool) (b : Sweep.Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (mark : Marked s (l+h) (2^R))
    (hd : d < h) (hr : h ≤ R) (move : e "mirrorBit" = d) (lim : H.eval κ e = h) :
    ∃ t, Runs D κ p e (flag high H) s t ∧ Preserves s t ["B"] ∧
      t "B" 0 = if active high l h d then 1 else 0 := by
  have bound := high_bound (show 3 ≤ R by have := b.spare; omega)
  let k := 2*d + if high then 0 else 1
  have hk : k < 2^R := by unfold k; split <;> omega
  have im : (middle high).idx.eval κ e = 2^R+k := by
    cases high <;> simp [middle,Index.eval,Size.eval,b.f,move,k]
    omega
  have il : (lower H).idx.eval κ e = 2^R+(h+d) := by
    simp [lower,cell,Index.eval,Size.eval,b.f,move,lim,add_assoc]
  have fm : FitsRef D κ p e (middle high) := by
    unfold FitsRef
    rw [im]
    exact ⟨show 2^R+k+1 ≤ 3 * span p by omega,by decide⟩
  have fl : FitsRef D κ p e (lower H) := by
    unfold FitsRef
    rw [il]
    exact ⟨show 2^R+(h+d)+1 ≤ 3 * span p by omega,by decide⟩
  have fz : FitsRef D κ p e (ptr "R") := local_fits (by decide)
  have m : Stripes.get s κ e (middle high) = if l+h ≤ k then 1 else 0 := by
    rw [Stripes.get,im]
    exact mark.mark _ (by omega)
  have a : Stripes.get s κ e (lower H) = if l ≤ d then 1 else 0 := by
    rw [Stripes.get,il]
    simp only [← show l+h ≤ h+d ↔ l ≤ d by omega]
    exact mark.mark _ (by omega)
  have z : Stripes.get s κ e (ptr "R") = 0 := mark.zero 0 (Nat.two_pow_pos R)
  refine ⟨_,Runs.sel (s := s) (z := ptr "B") (local_fits (by decide)) fm
    (x := if high then lower H else ptr "R") (by cases high <;> assumption)
    (y := if high then ptr "R" else lower H) (by cases high <;> assumption),?_,?_⟩
  · intro u hu
    exact Function.update_of_ne (by simpa [ptr] using hu) _ _
  · unfold ptr at z
    cases high
    · by_cases hm : l+h ≤ 2*d+1 <;>
        simp [Stripes.set,put,m,k,hm,a,z,ptr,Index.eval,active,MirrorScan.active,
          active_one D,show 2*d+1 < l+h ↔ ¬ l+h ≤ 2*d+1 by omega]
    · by_cases hm : l+h ≤ 2*d <;>
        simp [Stripes.set,put,m,k,hm,a,z,ptr,Index.eval,active,MirrorScan.active,active_one D]

private theorem restrict_run (high : Bool) (b : Sweep.Room D p e (2^R))
    (en : s "B" 0 = if active high l h d then 1 else 0)
    (raw : Has (s "Dg") 0 (2^R) (BitPlanes.plane D (l+h-1-d))) :
    ∃ t, Runs D κ p e restrictMask s t ∧ Preserves s t ["Dg"] ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (edge high l h d).mask) := by
  let f := BitPlanes.mask D (edge high l h d).mask
  have init : Sweep.writes s "Dg" 0 f = s := by simp [Sweep.writes]
  refine ⟨_,?_,writes_frame (s := s) (z := "Dg") (2^R) f,
    fun j hj => by rw [zero_add,writes_before _ hj]⟩
  suffices run : Runs D κ p e restrictMask (Sweep.writes s "Dg" 0 f)
      (Sweep.writes s "Dg" (2^R) f) by rwa [init] at run
  refine Runs.loop (v := fun j => Sweep.writes s "Dg" j f) (sz := "F") b.f ?_
  intro j hj
  have ft : FitsRef D κ p (bindVar e "c" j) (ptr "B") := local_fits (by decide)
  have fx : FitsRef D κ p (bindVar e "c" j) (cell "Dg") := by
    simpa [FitsRef,cell,Index.eval,Size.eval,bindVar] using hj.trans_le (b.fits (by decide))
  have rs := Runs.sel (s := Sweep.writes s "Dg" j f) fx ft fx ft
  have rawj := raw j hj
  rw [zero_add] at rawj
  rw [← Sweep.writes_succ]
  cases ha : active high l h d <;>
    simpa [Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,bindVar,Sweep.writes_current,
      writes_other _ (show "B" ≠ "Dg" by decide),en,ha,active_one D,f,edge,rawj,
      BitPlanes.plane,BitPlanes.mask] using rs

private theorem reflected (b : Sweep.Bounds D p e r R v)
    (hd : d < h) (hr : h ≤ R) (hi : i < 2^R) :
    (slice 1 (l+h) (shifted D (d+1) i).val : ZMod D.q) =
      BitPlanes.plane D (l+h-1-d) i := by
  have small : i*2^(d+1) < D.q := by
    have h1 := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (d+1))
    rw [← pow_add] at h1
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show R+(d+1)+1 ≤ D.K by have := b.small; omega)
    rw [pow_succ] at h2
    unfold Dims.q
    omega
  unfold MirrorScan.shifted
  rw [BitPlanes.digit small,BitPlanes.plane,BitPlanes.mask]
  have eq := bit_high (Nat.two_pow_pos (d+1)) (show d+1 ≤ l+h by omega) i
  rw [add_zero,show l+h-(d+1) = l+h-1-d by omega] at eq
  rw [eq]
  rfl

private theorem digits_run {top : Size} (b : Sweep.Bounds D p e r R v)
    (hd : d < h) (hr : h ≤ R) (stable : ∀ j, top.eval κ (bindVar e "c" j) = l+h)
    (q : Has (s "Q") 0 (2^R) (shifted D d)) :
    ∃ t, Runs D κ p e (digits top) s t ∧ Preserves s t ["Q","Dg"] ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.plane D (l+h-1-d)) ∧
      Has (t "Q") 0 (2^R) (shifted D (d+1)) := by
  let a := Sweep.writes s "Q" (2^R) (fun j => s "Q" j + s "Q" j)
  have ra : Runs D κ p e (scanTo "Q" (.add "Q" "Q")) s a :=
    Sweep.scan_run _ b.toRoom (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have rb := Sweep.scan_run (κ := κ) (s := a) (z := "Dg") (.digit "Q" top) b.toRoom
    (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have qa (j : ℕ) (hj : j < 2^R) : a "Q" j = shifted D (d+1) j := by
    simp only [Has,zero_add] at q
    unfold a
    rw [writes_before _ hj,q j hj]
    simp [MirrorScan.shifted,pow_succ,mul_two,mul_add]
  refine ⟨_,.cons ra (.cons rb .nil),(writes_frame _ _).chain (writes_frame _ _),?_,?_⟩
  · intro j hj
    rw [zero_add,writes_before _ hj,Sweep.LaneOp.val,stable j,qa j hj]
    exact reflected b hd hr hj
  · intro j hj
    rw [zero_add,writes_other _ (by decide),qa j hj]

private theorem round_run (high : Bool) (b : Sweep.Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (mark : Marked s (l+h) (2^R))
    (hd : d < h) (hr : h ≤ R) (move : e "mirrorBit" = d)
    (lo : At κ e L l) (hi : At κ e H h)
    (q : Has (s "Q") 0 (2^R) (shifted D d)) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (round high L H) s t ∧ Preserves s t scratch ∧
      Has (t "Q") 0 (2^R) (shifted D (d+1)) ∧
      Has (t "X") 0 (2^R) (fun i => x ((edge high l h d).read i)) := by
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (len := "F") (bit := "mirrorBit")
    (κ := κ) (d := d) b.k hu b.f b.space (b.toRoom.fits (by decide)) (by decide)
    (by decide) (by intros; simp [Size.eval,bindVar,move])
  obtain ⟨u,ru,fu,raw,qu⟩ := digits_run (s := a) (κ := κ) (l := l) (top := L+H)
    b hd hr (by intro j; simp [Size.eval,lo.stable,hi.stable])
    (by rw [ha.frame _ (by decide)]; exact q)
  have f : Preserves s u scratch := (ha.frame.chain fu).more (by simp [MirrorScan.scratch])
  obtain ⟨w,rw',fw,en⟩ := flag_run high b alloc (mark.keep f) hd hr move hi.val
  obtain ⟨m,rm,fm,mask⟩ := restrict_run (κ := κ) high b.toRoom en
    (by rw [fw _ (by decide)]; exact raw)
  obtain ⟨t,rt,ft,out⟩ := MirrorScan.route_run (s := m) (x := x) b.toRoom alloc
    (hd.trans_le hr) (show Size.eval κ e "mirrorBit" = d from move)
    (by rw [fm _ (by decide),fw _ (by decide),fu _ (by decide)]; exact ha.data) mask
    (by rw [fm _ (by decide),fw _ (by decide),fu _ (by decide),ha.frame _ (by decide)]; exact input)
  refine ⟨_,.cons ra (.cons ru (.cons rw' (.cons rm (.cons rt .nil)))),
    (((f.chain fw).chain fm).chain ft).more (by simp [MirrorScan.scratch]),?_,?_⟩
  · rw [ft _ (by decide),fm _ (by decide),fw _ (by decide)]
    exact qu
  · intro j hj
    rw [out j hj,FlatPass.switch,CoeffFFT.tab_at _ _ hj]
    cases hc : (edge high l h d).mask j <;> simp [RotatePlanes.scan,Gate.read,hc]
    rfl

theorem sweep_run (high : Bool) (b : Sweep.Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (mark : Marked s (l+h) (2^R))
    (lo : Endpoint κ e L l) (hi : Endpoint κ e H h) (hr : h ≤ R)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (sweep high L H) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (fun i => x (FlatFFT.pull (edges high l h h) i)) := by
  have fit : 2^R < cap D p "Q" := by
    have := Nat.two_pow_pos R
    rw [cap_local (by decide)]
    omega
  obtain ⟨u,ru,fu,qu⟩ := BitPlanes.Stream.init_run (κ := κ) (len := "F") b.k hu b.f fit
  let I (d : ℕ) (w : Bank D) := Preserves s w scratch ∧
    Has (w "Q") 0 (2^R) (shifted D d) ∧
    Has (w "X") 0 (2^R) (fun i => x (FlatFFT.pull (edges high l h d) i))
  have init : I 0 u := by
    refine ⟨fu.more (by simp [MirrorScan.scratch]),?_,?_⟩
    · intro j hj
      simpa [BitPlanes.Stream.quotient,MirrorScan.shifted] using qu j (by omega)
    · rw [fu _ (by decide)]
      exact input
  suffices result : ∃ t, Runs D κ p e (.loop "mirrorBit" H (round high L H)) u t ∧ I h t by
    obtain ⟨t,rt,ft,_,out⟩ := result
    exact ⟨_,.cons ru (.cons rt .nil),ft,out⟩
  refine Runs.loop_inv (I := I) hi.val init ?_
  rintro d hd w ⟨fw,qw,xw⟩
  have unit : w "U" 0 = 1 := by rw [fw _ (by decide),hu]
  obtain ⟨t,rt,ft,qt,xt⟩ := round_run high (b.bind "mirrorBit" d) alloc unit
    (mark.keep fw) hd hr (by simp [bindVar]) (lo.step d) (hi.step d) qw xw
  refine ⟨t,rt,fw.again ft,qt,?_⟩
  intro j hj
  rw [xt j hj]
  simp [edges,List.range_succ,FlatFFT.pull]

/-- The entire F-word output is specified, including all padded cells.
Only U[0] and the X prefix have input requirements. -/
theorem runs (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : Endpoint κ e L l) (hi : Endpoint κ e H h) (lh : l ≤ h) (hr : h ≤ R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L H) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (fun i => x (address l h i)) := by
  have bound := high_bound (show 3 ≤ R by have := b.spare; omega)
  have top : (L+H).eval κ e = l+h := by simp [Size.eval,lo.val,hi.val]
  obtain ⟨a,ra,fa,_,ma,za⟩ := ShiftScan.setup_run b.toRoom hu (by omega)
    top (by omega) (Nat.two_pow_pos R)
  have mark : Marked a (l+h) (2^R) := ⟨ma,fun j hj => by
    simpa [BitPlanes.mask] using za j hj⟩
  have unit : a "U" 0 = 1 := by rw [fa _ (by decide),hu]
  obtain ⟨u,ru,fu,xu⟩ := sweep_run (x := x) false b alloc unit mark lo hi hr
    (by rw [fa _ (by decide)]; exact input)
  obtain ⟨w,rw',fw,xw⟩ := sweep_run (s := u) true b alloc
    (by rw [fu _ (by decide),unit]) (mark.keep fu) lo hi hr xu
  have f := fu.again fw
  obtain ⟨t,rt,ft,xt⟩ := sweep_run (s := w) false b alloc
    (by rw [f _ (by decide),unit]) (mark.keep f) lo hi hr xw
  refine ⟨t,.cons ra (.cons ru (.cons rw' (.cons rt .nil))),
    (fa.chain (f.again ft)).more (by simp [MirrorScan.scratch,changes]),?_⟩
  simpa only [address,schedule,FlatPack.pull_append] using xt

/-! ## Compatibility with the packed layout -/

/-- Shift the exact reference swap list to the physical bit offset. -/
def gates (l h : ℕ) := (mirrors (h-l) ((h-l)/2)).map (Linear.liftGate l)

theorem gates_legal (hr : h ≤ R) : FlatPack.Legal R (gates l h) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  obtain ⟨d,hd,ha⟩ := List.mem_flatMap.mp ha
  rw [List.mem_range] at hd
  have lift {b c : ℕ} (hb : b < h-l) (hc : c < h-l) (hne : c ≠ b) :
      let f := Linear.liftGate l (controlled b c)
      f.bit < R ∧ (f = FlatPack.toggle f.bit ∨
        ∃ u < R, u ≠ f.bit ∧ f = controlled f.bit u) := by
    refine ⟨show b+l < R by omega, Or.inr ⟨c+l,by omega,show c+l ≠ b+l by omega,?_⟩⟩
    exact FlatPass.control_plane l b c
  simp only [exchange,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> apply lift <;> omega

private theorem lifted (gs : List Gate) (j : ℕ) (hi : i < 2^l) :
    FlatFFT.pull (gs.map (Linear.liftGate l)) (j*2^l+i) =
      FlatFFT.pull gs j * 2^l+i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons]
    change (Linear.liftGate l g).read (FlatFFT.pull _ _) = g.read (FlatFFT.pull gs j) * 2^l+i
    rw [ih,Linear.lift_read _ _ hi]

private theorem mirror_bit (n j k : ℕ) :
    (FlatFFT.pull (mirrors n (n/2)) j).testBit k =
      j.testBit (if k < n then n-1-k else k) := by
  by_cases hk : k < n
  · rw [mirrors_bit (by omega) hk]
    congr 1
    split_ifs <;> omega
  · rw [ite_eq_right hk]
    suffices outside : ∀ gs : List Gate, FlatFFT.Fits n gs →
        (FlatFFT.pull gs j).testBit k = j.testBit k from
      outside _ (mirrors_fits (by omega))
    intro gs hf
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have := hf g (by simp)
      change (g.read (FlatFFT.pull gs j)).testBit k = _
      rw [Gate.bit_read,ite_eq_right (by omega)]
      exact ih fun f h => hf f (by simp [h])

theorem gates_eq (l h j : ℕ) : FlatFFT.pull (gates l h) j = address l h j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [address_bit]
  have hi := Nat.mod_lt j (Nat.two_pow_pos l)
  generalize he : j % 2^l = i at hi
  have eq : j/2^l * 2^l+i = j := by rw [← he,Nat.div_add_mod']
  conv => lhs; arg 1; arg 2; rw [← eq]
  conv => rhs; arg 1; rw [← eq]
  rw [gates,lifted _ _ hi]
  by_cases hk : k < l
  · rw [reflect,ite_eq_right (by omega),bit_low hi hk,bit_low hi hk]
  · have hm : l ≤ reflect l h k := by unfold reflect; split <;> omega
    rw [bit_high hi (by omega : l ≤ k),mirror_bit,bit_high hi hm]
    congr 1
    unfold reflect
    split_ifs <;> omega

/-- In block coordinates the high part j and the low part i pass
through unchanged. This does not need a bound on j. -/
theorem address_block {n k : ℕ} (j : ℕ) (hk : k < 2^n) (hi : i < 2^l) :
    address l (l+n) ((j*2^n+k)*2^l+i) = (j*2^n+rev n k)*2^l+i := by
  have eq : FlatFFT.pull (mirrors n (n/2)) (j*2^n+k) = j*2^n+rev n k := by
    apply Nat.eq_of_testBit_eq
    intro d
    rw [mirror_bit]
    by_cases hd : d < n
    · rw [ite_eq_left hd,bit_low hk (by omega),bit_low (rev_lt n k) hd,rev_bit hd]
    · rw [ite_eq_right hd,bit_high hk (by omega),bit_high (rev_lt n k) (by omega)]
  rw [← gates_eq,gates,Nat.add_sub_cancel_left,lifted _ _ hi,eq]

theorem runs_rows {n : ℕ} (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : Endpoint κ e L l) (hi : Endpoint κ e H (l+n)) (hr : l+n ≤ R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L H) s t ∧ Preserves s t changes ∧
      ∀ j k i, k < 2^n → i < 2^l → (j*2^n+k)*2^l+i < 2^R →
        t "X" ((j*2^n+k)*2^l+i) = x ((j*2^n+rev n k)*2^l+i) := by
  obtain ⟨t,rt,ft,out⟩ := runs b alloc lo hi (by omega) hr hu input
  refine ⟨t,rt,ft,?_⟩
  intro j k i hk hi hf
  simpa only [zero_add,address_block j hk hi] using out _ hf

/-- Reversing the reference list has exactly the same effect on the arena.
This lets the inverse relocation reuse the circuit without reversing any loop. -/
theorem moves_reverse (hr : h ≤ R) (x : Mem D) (hi : i < 2^R) :
    FlatPack.moves R (gates l h).reverse x i = FlatPack.moves R (gates l h) x i := by
  have legal : FlatPack.Legal R (gates l h) := gates_legal hr
  have undo := legal.undo (address l h i)
  rw [gates_eq,address_involutive l h i] at undo
  rw [FlatPack.moves_at legal.rev _ hi,FlatPack.moves_at legal _ hi,undo,gates_eq]

theorem runs_moves (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : Endpoint κ e L l) (hi : Endpoint κ e H h) (lh : l ≤ h) (hr : h ≤ R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L H) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPack.moves R (gates l h) x) := by
  obtain ⟨t,rt,ft,out⟩ := runs b alloc lo hi lh hr hu input
  refine ⟨t,rt,ft,?_⟩
  intro j hj
  rw [out j hj,FlatPack.moves_at (gates_legal hr) x hj,gates_eq]

/-! ## Constant work in scans for short intervals

The two- and three-bit gaps each require just one exchange. Generate
the two address planes once, then change their roles by contiguous copies.
Here P denotes the last included bit, so the end Size needs no subtraction.
-/

namespace Short
open Sweep (transfer transfer_run)

variable {P : Size} {u : ℕ}

def changes := ["B","H","Dg","Q","X","direct","wrap"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

def node (L P : Size) : Node := .seq [
  BitPlanes.generate "H" "F" L, BitPlanes.generate "Dg" "F" P,
  MirrorScan.route L,
  transfer "Q" "H", transfer "H" "Dg", transfer "Dg" "Q",
  MirrorScan.route P,
  transfer "Dg" "H", transfer "H" "Q",
  MirrorScan.route L]

private theorem copy {src dst : String} {y : Mem D}
    (b : Sweep.Bounds D p e r R v) (hd : dst ∈ localNames) (hs : src ∈ localNames)
    (data : Has (s src) 0 (2^R) y) :
    ∃ t, Runs D κ p e (transfer dst src) s t ∧ Preserves s t [dst] ∧
      Has (t dst) 0 (2^R) y := by
  obtain ⟨t,rt,ft,xt⟩ := transfer_run (κ := κ) b s hd hs
  refine ⟨t,rt,ft,fun j hj => (xt j hj).trans ?_⟩
  simpa using data j hj

private theorem control (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : At κ e L l) (hr : l < R)
    (dir : Has (s "H") 0 (2^R) (BitPlanes.plane D l))
    (mask : Has (s "Dg") 0 (2^R) (BitPlanes.plane D u))
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (MirrorScan.route L) s t ∧ Preserves s t ["X","direct","wrap"] ∧
      Has (t "X") 0 (2^R) (fun i => x ((controlled l u).read i)) := by
  obtain ⟨t,rt,ft,out⟩ := MirrorScan.route_run (g := fun i => i.testBit u)
    b.toRoom alloc hr lo.val dir mask input
  refine ⟨t,rt,ft,fun j hj => ?_⟩
  rw [out j hj,FlatPass.switch,CoeffFFT.tab_at _ _ hj]
  cases hc : j.testBit u <;> simp [RotatePlanes.scan,Gate.read,controlled,hc]

/-- This circuit works for any two distinct in-bounds endpoints. -/
theorem exchange_run (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : At κ e L l) (last : At κ e P u) (lu : l < u) (ur : u < R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L P) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (fun i => x (FlatFFT.pull (exchange l u) i)) := by
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (len := "F") (bit := L)
    (κ := κ) (d := l) b.k hu b.f b.space (b.toRoom.fits (by decide)) (by decide)
    (by decide) (fun j _ => lo.stable j)
  obtain ⟨c,rc,hc⟩ := BitPlanes.run (dst := "Dg") (len := "F") (bit := P)
    (κ := κ) (d := u) b.k (show a "U" 0 = 1 by rw [ha.frame _ (by decide),hu])
    b.f b.space (b.toRoom.fits (by decide)) (by decide) (by decide) (fun j _ => last.stable j)
  have dir : Has (c "H") 0 (2^R) (BitPlanes.plane D l) := by
    rw [hc.frame _ (by decide)]
    exact ha.data
  obtain ⟨m,rm,fm,xm⟩ := control (x := x) b alloc lo (lu.trans ur) dir hc.data
    (by rw [hc.frame _ (by decide),ha.frame _ (by decide)]; exact input)
  obtain ⟨q,rq,fq,dq⟩ := copy (κ := κ) (s := m) (dst := "Q") (src := "H")
    (y := BitPlanes.plane D l) b (by decide) (by decide) (by rw [fm _ (by decide)]; exact dir)
  obtain ⟨w,rw',fw,dw⟩ := copy (κ := κ) (s := q) (dst := "H") (src := "Dg")
    (y := BitPlanes.plane D u) b (by decide) (by decide)
    (by rw [fq _ (by decide),fm _ (by decide)]; exact hc.data)
  have qw : Has (w "Q") 0 (2^R) (BitPlanes.plane D l) := by rw [fw _ (by decide)]; exact dq
  obtain ⟨z,rz,fz,dz⟩ := copy (κ := κ) (dst := "Dg") b (by decide) (by decide) qw
  have hz : Has (z "H") 0 (2^R) (BitPlanes.plane D u) := by rw [fz _ (by decide)]; exact dw
  have moved := (fq.chain fw).chain fz
  have xz := xm
  rw [← moved "X" (by decide)] at xz
  obtain ⟨n,rn,fn,xn⟩ := control b alloc last ur hz dz xz
  obtain ⟨y,ry,fy,dy⟩ := copy (κ := κ) (s := n) (dst := "Dg") (src := "H")
    (y := BitPlanes.plane D u) b (by decide) (by decide) (by rw [fn _ (by decide)]; exact hz)
  obtain ⟨g,rg,fg,dg⟩ := copy (κ := κ) (s := y) (dst := "H") (src := "Q")
    (y := BitPlanes.plane D l) b (by decide) (by decide)
    (by rw [fy _ (by decide),fn _ (by decide),fz _ (by decide)]; exact qw)
  rw [← (fy.chain fg) "X" (by decide)] at xn
  obtain ⟨t,rt,ft,xt⟩ := control (u := u) b alloc lo (lu.trans ur) dg
    (by rw [fg _ (by decide)]; exact dy) xn
  refine ⟨t,.cons ra (.cons rc (.cons rm (.cons rq (.cons rw' (.cons rz
    (.cons rn (.cons ry (.cons rg (.cons rt .nil))))))))),?_,xt⟩
  exact (((((((ha.frame.chain hc.frame).chain fm).chain moved).chain fn).chain fy).chain fg).chain
    ft).more (by simp [changes])

/-- For widths two and three, exchanging the endpoints is the whole reversal. -/
theorem runs (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : At κ e L l) (last : At κ e P u) (lu : l < u) (small : u ≤ l+2) (ur : u < R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L P) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (fun i => x (address l (u+1) i)) := by
  obtain ⟨t,rt,ft,out⟩ := exchange_run b alloc lo last lu ur hu input
  refine ⟨t,rt,ft,fun j hj => (out j hj).trans (congrArg x ?_)⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [exchange_bit lu.ne,address_bit]
  congr 1
  unfold reflect
  split_ifs <;> omega

/-- Use an end-exclusive interval just like the general implementation.
The caller supplies the last bit as L+1 or L+2. -/
theorem runs_moves (b : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (lo : At κ e L l) (last : At κ e P u) (lu : l < u) (small : u ≤ l+2) (ur : u < R)
    (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (node L P) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPack.moves R (gates l (u+1)) x) := by
  obtain ⟨t,rt,ft,out⟩ := runs b alloc lo last lu small ur hu input
  refine ⟨t,rt,ft,?_⟩
  intro j hj
  rw [out j hj,FlatPack.moves_at (gates_legal ur) x hj,gates_eq]

namespace Cost

def scan := node "lo" "last"

def program (S l u : ℕ) : Implementation where
  name := "Short interval reversal"
  sizes := [("K",width S),("F",Sweep.total S),("lo",.const l),("last",.const u),
    ("lgF",Sweep.addrBits S),("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"ShortReverse",["X","U"],["X"],scan⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S l u : ℕ) : (program S l u).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hS : 0 < S) (κ l u : ℕ) :
    let env := (program S l u).sizeEnv κ
    Sweep.Bounds (dims S κ) (Sweep.arena S κ) env (ringExp S κ) (Sweep.R S κ)
      (Sweep.splits S κ) ∧ 2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) ∧
      At κ env "lo" l ∧ At κ env "last" u :=
  ⟨Sweep.Bounds.of_dims hS rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le,
    ⟨rfl,fun _ => rfl⟩,⟨rfl,fun _ => rfl⟩⟩

def expanded (F K L P : Size) :=
  let copy := F*K
  let choose := K+K+K+K
  let selectCost := F*(choose+(1+2*K+2*K+2*K+2*K))
  let route := copy + (copy + (selectCost + selectCost))
  let tail := route + (copy + (copy + route))
  BitPlanes.Cost.expanded K F L + (BitPlanes.Cost.expanded K F P +
    (route + (copy + (copy + (copy + tail)))))

theorem work_expanded (S l u : ℕ) :
    scan.work (program S l u) = expanded (Sweep.total S) (width S) (.const l) (.const u) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S l u κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    (scan.work (program S l u)).evalK κ = 8*K + F*(101*K+10+2*l+2*u) := by
  rw [work_expanded]
  have calcWork (F K L P : Size) : (expanded F K L P).evalK κ =
      8*K.evalK κ + F.evalK κ*(101*K.evalK κ+10+2*L.evalK κ+2*P.evalK κ) := by
    simp only [expanded,BitPlanes.Cost.expanded,Size.evalK,Size.eval]
    ring
  exact calcWork _ _ _ _

theorem work_le (S κ : ℕ) (lu : l < u) (ur : u < Sweep.R S κ) :
    (scan.work (program S l u)).evalK κ ≤ 103 * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let F := Sweep.L S κ
  let K := (dims S κ).K
  have hk : 4*Sweep.R S κ + 6 + 1 < K := Sweep.signed_room S κ
  have hf : 8 ≤ F := by
    apply le_trans (show 8 ≤ 2^6 by decide)
    exact Nat.pow_le_pow_right (by decide) (by unfold Sweep.R; omega)
  have core := Nat.mul_le_mul_left F (show 101*K+10+2*l+2*u ≤ 102*K by omega)
  exact (Nat.add_le_add (Nat.mul_le_mul_right K hf) core).trans_eq (by unfold F K; ring)

end Cost

end Short

/-! ## Circuit validity and resource bounds on the FFT arena -/

namespace Cost

def scan := node "lo" "hi"

def program (S l h : ℕ) : Implementation where
  name := "Address interval reversal"
  sizes := [("K",width S),("F",Sweep.total S),("lo",.const l),("hi",.const h),
    ("lgF",Sweep.addrBits S),("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Reverse",["X","U"],["X"],scan⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S l h : ℕ) : (program S l h).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hS : 0 < S) (κ l h : ℕ) :
    let env := (program S l h).sizeEnv κ
    Sweep.Bounds (dims S κ) (Sweep.arena S κ) env (ringExp S κ) (Sweep.R S κ)
      (Sweep.splits S κ) ∧ 2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) ∧
      Endpoint κ env "lo" l ∧ Endpoint κ env "hi" h :=
  ⟨Sweep.Bounds.of_dims hS rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le,
    ⟨rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩,⟨rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩⟩

def scratchBits (S l h κ : ℕ) :=
  let g := program S l h
  ((g.buffers.filter (fun b => b.name != "X" && b.name != "U")).map fun b =>
    b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S l h κ : ℕ) :
    scratchBits S l h κ = 24 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+(a+0))))))) = _
  unfold a
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

/-- Charge strides 2 and 1 for the two marker heads and full buffer
lengths for both power-of-two snapshot offsets. -/
def perBit (F K L H : Size) :=
  let choose := K+K+K+K
  let ar := K+(K+K+K)
  let dir := BitPlanes.Cost.expanded K F H
  let top := L+H
  let digit := (K+1+(top+1*top))+(K+K)
  let controls := F*(ar+moves K 3) + F*(digit+moves K 2)
  let restrict := F*(choose+moves K 2)
  let selectCost := F*(choose+moves K 4)
  let routeCost := F*K + (F*K + (selectCost + selectCost))
  let full := (3*F)*K
  (dir + (controls + (choose + (restrict + routeCost)))) +
    (1 + 2*(2*K) + 2*K + full + full)

def expanded (F K L H : Size) :=
  let ar := K+(K+K+K)
  let init := ar + F*(ar+moves K 2)
  let pass := Size.plus init (Size.times H (perBit F K L H))
  ShiftScan.Cost.initial F K + (pass + (pass + pass))

theorem work_expanded (S l h : ℕ) :
    scan.work (program S l h) = expanded (Sweep.total S) (width S) (.const l) (.const h) := by
  rcases h with _|_|h <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem perBit_eval (F K L H : Size) (κ : ℕ) :
    (perBit F K L H).evalK κ =
      14*K.evalK κ + 1 + F.evalK κ * (66*K.evalK κ + 8 +
        2*L.evalK κ + 4*H.evalK κ) := by
  simp only [perBit,Size.evalK,Size.eval,moves,BitPlanes.Cost.expanded]
  ring

private theorem expanded_eval (F K : Size) (l h κ : ℕ) :
    let init := K+(K+K+K) + F*((K+(K+K+K))+moves K 2)
    let pass := init.evalK κ + h*(perBit F K (.const l) (.const h)).evalK κ
    (expanded F K (.const l) (.const h)).evalK κ =
      (ShiftScan.Cost.initial F K).evalK κ + (pass + (pass + pass)) := by
  rcases h with _|_|h
  · dsimp only
    rw [zero_mul,add_zero]
    rfl
  · dsimp only
    rw [zero_add,one_mul]
    rfl
  · rfl

theorem exact_work (S l h κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    (scan.work (program S l h)).evalK κ =
      F*(15*K+2) + 3*(4*K + F*(8*K+1) +
        h*(14*K+1 + F*(66*K+8+2*l+4*h))) := by
  have initial (F K : Size) : (ShiftScan.Cost.initial F K).evalK κ =
      F.evalK κ * (15*K.evalK κ+2) := by
    change (F*(K+moves K 1) + (F*((K+(K+K+K))+moves K 3) + (F*K + F*K))).evalK κ = _
    simp only [Size.evalK,Size.eval,moves]
    ring
  have init (F K : Size) :
      (K+(K+K+K) + F*((K+(K+K+K))+moves K 2)).evalK κ =
      4*K.evalK κ + F.evalK κ*(8*K.evalK κ+1) := by
    simp only [Size.evalK,Size.eval,moves]
    ring
  rw [work_expanded,expanded_eval]
  dsimp only
  rw [initial,init,perBit_eval]
  change _ + _ = Sweep.L S κ * (15*(dims S κ).K+2) + _
  simp only [show (Sweep.total S).evalK κ = Sweep.L S κ from rfl,
    show (width S).evalK κ = (dims S κ).K from rfl,
    show (Size.const l).evalK κ = l from rfl,show (Size.const h).evalK κ = h from rfl]
  ring

theorem work_le (S κ : ℕ) (lh : l ≤ h) (hr : h ≤ Sweep.R S κ) :
    (scan.work (program S l h)).evalK κ ≤
      (46+207*h) * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let F := Sweep.L S κ
  let K := (dims S κ).K
  have hk : 4*Sweep.R S κ + 6 + 1 < K := Sweep.signed_room S κ
  have hf : 15 ≤ F := by
    apply le_trans (show 15 ≤ 2^6 by decide)
    exact Nat.pow_le_pow_right (by decide) (by unfold Sweep.R; omega)
  have small := Nat.mul_le_mul_right K hf
  have start := Nat.mul_le_mul_left F (show 15*K+2 ≤ 16*K by omega)
  have init : 4*K + F*(8*K+1) ≤ F*(10*K) := by
    have := Nat.mul_le_mul_left F (show 8*K+1 ≤ 9*K by omega)
    rw [show 10*K = 9*K+K by omega,Nat.mul_add F (9*K)]
    omega
  have per : 14*K+1 + F*(66*K+8+2*l+4*h) ≤ F*(69*K) := by
    have := Nat.mul_le_mul_left F (show 66*K+8+2*l+4*h ≤ 68*K by omega)
    rw [show 69*K = 68*K+K by omega,Nat.mul_add F (68*K)]
    omega
  exact (Nat.add_le_add start (Nat.mul_le_mul_left 3
    (Nat.add_le_add init (Nat.mul_le_mul_left h per)))).trans_eq (by unfold F K; ring)

/-- Uniform even if the caller changes the endpoints with κ. -/
def budget (S : ℕ) : Size := (46+207*Sweep.addrBits S) * Sweep.total S * width S

theorem work_budget (S κ : ℕ) (lh : l ≤ h) (hr : h ≤ Sweep.R S κ) :
    (scan.work (program S l h)).evalK κ ≤ (budget S).evalK κ :=
  (work_le S κ lh hr).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 207 hr) 46)))

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,4⟩ := by
  have hn : IsTheta (46+207*Sweep.addrBits S : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.addrBits Sweep.bound
    generalize addr S = n
    cases n <;> apply Size.order_sound <;> rfl
  exact (hn.mul (Sweep.memory_order S)).congr fun _ => (Nat.mul_assoc _ _ _).symm

/-- For intervals ending at R the uniform envelope is tight in order. -/
theorem full_order (S : ℕ) (lowerBit : ℕ → ℕ) (hl : ∀ κ, lowerBit κ ≤ Sweep.R S κ) :
    IsTheta (fun κ =>
      (scan.work (program S (lowerBit κ) (Sweep.R S κ))).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨upper,lower⟩ := h κ hκ
  constructor
  · exact (work_budget S κ (hl κ) le_rfl).trans
      (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [exact_work]
    change (46 + 207*Sweep.R S κ) * Sweep.L S κ * (dims S κ).K ≤ _
    generalize Sweep.R S κ = r
    generalize Sweep.L S κ = f
    generalize (dims S κ).K = m
    generalize lowerBit κ = z
    ring_nf
    omega

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.RangeMirror
