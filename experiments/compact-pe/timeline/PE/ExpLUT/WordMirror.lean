import PE.ExpLUT.RangeMirror
import PE.ExpLUT.AdaptiveMarks

/-!
# Address reversal with two word endpoints

The first sweep performs the lower and upper XORs in that order.
The second performs only the lower XORs to finish each exchange.
The countdown for l+h paints the center marker and builds a scalar seed
2^(3R-l-h). Each pass doubles a copy once per physical bit d. A counter
with this increment presents bit l+h-1-d at the fixed digit position 3R.
Adding one to the increment puts the ordinary address in the low R bits.
An inactive gate uses increment one. Both digits come from this counter.
The increasing scan snapshots only the backward neighbor. The forward
neighbor still holds its original value when read.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordMirror
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatFFT
open Sweep (Bounds)
open Sweep.Router (active_one)
open RangeMirror (middle edge edges active)

variable {D : Dims} {κ R l h d r v i n : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def scratch := ["Q","tmp","B","Dg","H","X","wrap"]
def changes := ["J","O","L","R"] ++ scratch

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,scratch,localNames]

private theorem triple_lt (b : Bounds D p e r R v) : 3*R < 2^R := by
  have hr : 6 ≤ R := by have := b.spare; omega
  clear b
  induction R, hr using Nat.le_induction with
  | base => decide
  | succ R hr ih => rw [pow_succ]; omega

private theorem fits_mark {z : String} {j : ℕ} {a : Ref} (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hz : z ∈ localNames) (buf : a.buf = z)
    (idx : a.idx.eval κ e = 2^R+j) (hj : j ≤ 3*R) : FitsRef D κ p e a := by
  have := triple_lt b
  unfold FitsRef
  rw [idx,buf,cap_local hz]
  omega

private structure Clock (s t : Bank D) (R n i : ℕ) : Prop where
  frame : Preserves s t ["tmp","L","R","B"]
  count : t "tmp" 0 = (↑n : ZMod D.q) - ↑i
  cells : ∀ j ≤ i, t "L" (2^R+j) = if n ≤ j then 1 else 0
  seed : t "R" 0 = (↑(2^(i-n) : ℕ) : ZMod D.q)

private theorem tick_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hn : n ≤ 3*R) (hi : i < 3*R) (prev : Clock s t R n i) :
    ∃ u, Runs D κ p (bindVar e "mark" i) tick t u ∧ Clock s u R n (i+1) := by
  let a := bindVar e "mark" i
  have hk := (b.bind "mark" i).k
  have ft : FitsRef D κ p a (ptr "tmp") := local_fits (by decide)
  have fu : FitsRef D κ p a (ptr "U") := local_fits (by decide)
  have fr : FitsRef D κ p a (ptr "R") := local_fits (by decide)
  have fb : FitsRef D κ p a (ptr "B") := local_fits (by decide)
  have unit : t "U" 0 = 1 := by rw [prev.frame _ (by decide),hu]
  let x := cell "L" "mark" "F"
  let y := cell "L" "mark" (.add "F" 1)
  have ix : x.idx.eval κ a = 2^R+i := by simp [x,cell,Index.eval,Size.eval,a,bindVar,b.f]
  have iy : y.idx.eval κ a = 2^R+(i+1) := by
    simp [y,cell,Index.eval,Size.eval,a,bindVar,b.f]; omega
  have fx := fits_mark (z := "L") (b.bind "mark" i) alloc (by decide) rfl ix hi.le
  have fy := fits_mark (z := "L") (b.bind "mark" i) alloc (by decide) rfl iy hi
  let c := put t "B" 0 (if n ≤ i then t "R" 0 else 0)
  have rc : Runs D κ p a (.select (ptr "B") x (ptr "R") x) t c := by
    have h := Runs.sel (s := t) fb fx fr fx
    have read : Stripes.get t κ a x = if n ≤ i then 1 else 0 := by
      rw [Stripes.get,ix]; exact prev.cells i le_rfl
    rw [read] at h
    by_cases he : n ≤ i <;>
      simpa [c,he,active_one D,Stripes.set,Stripes.get,ptr,Index.eval] using h
  let w := put c "R" 0 (↑(2^(i+1-n) : ℕ))
  have rw' : Runs D κ p a (add (ptr "R") (ptr "R") (ptr "B")) c w := by
    have add_eq : c "R" 0 + c "B" 0 = (↑(2^(i+1-n) : ℕ) : ZMod D.q) := by
      by_cases he : n ≤ i
      · simp [c,put,he,prev.seed,show i+1-n = i-n+1 by omega,pow_succ,mul_two]
      · simp [c,put,he,prev.seed,show i+1-n = 0 by omega,show i-n = 0 by omega]
    simpa only [Stripes.set,Stripes.get,ptr,Index.eval,List.map_nil,List.sum_nil,
      Size.eval,zero_add,add_eq,w] using Runs.add (s := c) hk fr fr fb
  let val : ZMod D.q := ↑n - ↑(i+1 : ℕ)
  let g := put w "tmp" 0 val
  have rg : Runs D κ p a (sub (ptr "tmp") (ptr "tmp") (ptr "U")) w g := by
    convert Runs.sub (s := w) hk ft ft fu using 1
    simp [g,val,w,c,put,Stripes.set,Stripes.get,ptr,Index.eval,prev.count,unit,sub_sub]
  have lim := (triple_lt b).trans b.space
  have eq : val = 0 ↔ n = i+1 := by
    unfold val; rw [sub_eq_zero]
    refine ⟨fun he => ?_,fun he => congrArg _ he⟩
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show n < D.q by omega),
      Nat.mod_eq_of_lt (show i+1 < D.q by omega)] at this
  let u := put g "L" (2^R+(i+1)) (if n ≤ i+1 then 1 else 0)
  have ru : Runs D κ p a (.select y (ptr "tmp") x (ptr "U")) g u := by
    have sel := Runs.sel (s := g) fy ft fx fu
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,ix,iy] at sel
    change Runs _ _ _ _ _ _ (put g "L" (2^R+(i+1))
      (if g "tmp" 0 = 0 then g "U" 0 else g "L" (2^R+i))) at sel
    rw [show g "L" = t "L" from rfl,prev.cells i le_rfl,
      show g "tmp" 0 = val by simp [g,put],show g "U" 0 = 1 from unit,if_congr eq rfl rfl] at sel
    have latch : (if n = i+1 then 1 else if n ≤ i then 1 else 0) =
        (if n ≤ i+1 then 1 else 0 : ZMod D.q) := by split_ifs <;> first | rfl | omega
    rw [latch] at sel
    exact sel
  refine ⟨u,.cons rc (.cons rw' (.cons (.cons rg (.cons ru .nil)) .nil)),?_,?_,?_,?_⟩
  · intro z hz
    have old := prev.frame z hz
    simp at hz
    simp [u,g,w,c,put,hz,old]
  · simp [u,g,put,val]
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · simp [u,g,w,c,put,lt.ne,prev.cells j (by omega)]
    · simp [u,put]
  · simp [u,g,w,put]

private theorem center_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (lo : s "mid" 0 = (↑l : ZMod D.q))
    (hi : s "period" 0 = (↑h : ZMod D.q)) (pos : 0 < l) (lh : l ≤ h) (hr : h ≤ R) :
    ∃ t, Runs D κ p e center s t ∧ Preserves s t ["tmp","L","R","B"] ∧
      (∀ j ≤ 3*R, t "L" (2^R+j) = if l+h ≤ j then 1 else 0) ∧
      t "R" 0 = (↑(2^(3*R-(l+h)) : ℕ) : ZMod D.q) := by
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have fl : FitsRef D κ p e (ptr "L" "F") :=
    fits_mark (z := "L") (j := 0) b alloc (by decide) rfl
      (by simp [ptr,Index.eval,Size.eval,b.f]) (by omega)
  let a := put s "tmp" 0 (↑(l+h : ℕ))
  let c := put a "L" (2^R) 0
  let w := put c "R" 0 1
  have ra : Runs D κ p e (add (ptr "tmp") (ptr "mid") (ptr "period")) s a := by
    convert Runs.add (s := s) (z := ptr "tmp") (x := ptr "mid") (y := ptr "period")
      b.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide)) using 1
    simp [a,Stripes.set,Stripes.get,ptr,Index.eval,lo,hi]
  have rc : Runs D κ p e (sub (ptr "L" "F") (ptr "U") (ptr "U")) a c := by
    simpa [c,Stripes.set,ptr,Index.eval,Size.eval,b.f] using Runs.sub (s := a) b.k fl fu fu
  have rw' : Runs D κ p e (.copy (ptr "R") (ptr "U") 1) c w := by
    simpa [w,c,a,put,Stripes.set,Stripes.get,ptr,Index.eval,hu] using
      Runs.copy_one (s := c) (z := ptr "R") (local_fits (by decide)) fu
  have init : Clock s w R (l+h) 0 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz; simp at hz; simp [w,c,a,put,hz]
    · simp [w,c,a,put]
    · intro j hj
      simp [w,c,put,Nat.eq_zero_of_le_zero hj,show ¬ l+h ≤ 0 by omega]
    · simp [w,put]
  have len : top.eval κ e = 3*R := by simp [top,Size.eval,b.address]
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := fun j u => Clock s u R (l+h) j) len init
    (fun _ hj _ prev => tick_run b alloc hu (by omega) hj prev)
  exact ⟨t,.cons ra (.cons rc (.cons rw' (.cons rt .nil))),ht.frame,ht.cells,ht.seed⟩

structure Marked (s : Bank D) (R l h : ℕ) : Prop where
  unit : s "U" 0 = 1
  lower : AdaptiveMarks.Mask s "J" R l
  upper : AdaptiveMarks.Mask s "O" R h
  cut : ∀ j ≤ 3*R, s "L" (2^R+j) = if l+h ≤ j then 1 else 0
  seed : s "R" 0 = (↑(2^(3*R-(l+h)) : ℕ) : ZMod D.q)

theorem Marked.keep (m : Marked s R l h) (f : Preserves s t scratch) : Marked t R l h := by
  constructor
  · rw [f _ (by decide),m.unit]
  · unfold AdaptiveMarks.Mask; rw [f _ (by decide)]; exact m.lower
  · unfold AdaptiveMarks.Mask; rw [f _ (by decide)]; exact m.upper
  · rw [f _ (by decide)]; exact m.cut
  · rw [f _ (by decide),m.seed]

theorem setup_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (lo : s "mid" 0 = (↑l : ZMod D.q))
    (hi : s "period" 0 = (↑h : ZMod D.q)) (pos : 0 < l) (lh : l ≤ h) (hr : h ≤ R) :
    ∃ t, Runs D κ p e setup s t ∧ Preserves s t ["tmp","J","O","L","R","B"] ∧
      Marked t R l h := by
  obtain ⟨a,ra,fa,ma,_⟩ := AdaptiveMarks.paint_run (κ := κ) (z := "J") b alloc hu
    (by decide) (by decide) (by decide) (by decide) lo pos (lh.trans hr)
  have ua : a "U" 0 = 1 := by rw [fa _ (by decide),hu]
  have ha : a "period" 0 = (↑h : ZMod D.q) := by rw [fa _ (by decide),hi]
  obtain ⟨c,rc,fc,mc,_⟩ := AdaptiveMarks.paint_run (κ := κ) (z := "O") b alloc ua
    (by decide) (by decide) (by decide) (by decide) ha (pos.trans_le lh) hr
  have f := fa.chain fc
  obtain ⟨t,rt,ft,cut,seed⟩ := center_run (κ := κ) (s := c) (l := l) (h := h) b alloc
    (by rw [f _ (by decide),hu]) (by rw [f _ (by decide),lo])
    (by rw [f _ (by decide),hi]) pos lh hr
  refine ⟨t,.cons ra (.cons rc (.cons rt .nil)),(f.chain ft).more (by simp),
    ⟨?_,?_,?_,cut,seed⟩⟩
  · rw [ft _ (by decide),f _ (by decide),hu]
  · unfold AdaptiveMarks.Mask; rw [ft _ (by decide),fc _ (by decide)]; exact ma
  · unfold AdaptiveMarks.Mask; rw [ft _ (by decide)]; exact mc

def halfEnabled (high : Bool) (l h d : ℕ) := decide (d < h) && active high l h d

private theorem enable_run (high : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (m : Marked s R l h) (lh : l ≤ h) (hd : d < R)
    (move : e "mirrorBit" = d) :
    Runs D κ p e (enable high) s (put s (if high then "B" else "tmp") 0
      (if halfEnabled high l h d then 1 else 0)) := by
  have fm : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have marker (z : String) (hz : z ∈ localNames) :
      FitsRef D κ p e (cell z "mirrorBit" "F") :=
    fits_mark (j := d) b alloc hz rfl (by simp [cell,Index.eval,Size.eval,b.f,move]) (by omega)
  have mi : (middle high).idx.eval κ e = 2^R+(2*d+if high then 0 else 1) := by
    cases high <;> simp [middle,Index.eval,Size.eval,b.f,move]; omega
  have hm : 2*d+(if high then 0 else 1) ≤ 3*R := by split <;> omega
  have fc := fits_mark (z := "L") b alloc (by decide) rfl mi hm
  have cut : Stripes.get s κ e (middle high) =
      if l+h ≤ 2*d+(if high then 0 else 1) then 1 else 0 := by
    rw [Stripes.get,mi]; exact m.cut _ hm
  cases high
  · have lo : Stripes.get s κ e (cell "J" "mirrorBit" "F") =
        if l ≤ d then 1 else 0 := by
      simpa [Stripes.get,cell,Index.eval,Size.eval,b.f,move] using m.lower d (by omega)
    have run := Runs.sub (s := s) b.k fm (marker "J" (by decide)) fc
    rw [lo,cut] at run
    convert run using 1
    · rfl
    simp [Stripes.set,ptr,Index.eval,halfEnabled,active,MirrorScan.active]
    split_ifs <;> first | omega | simp
  · have hi : Stripes.get s κ e (cell "O" "mirrorBit" "F") =
        if h ≤ d then 1 else 0 := by
      simpa [Stripes.get,cell,Index.eval,Size.eval,b.f,move] using m.upper d (by omega)
    have run := Runs.sub (s := s) (z := ptr "B") b.k (local_fits (by decide)) fc (marker "O" (by decide))
    rw [hi,cut] at run
    convert run using 1
    · rfl
    simp [Stripes.set,ptr,Index.eval,halfEnabled,active,MirrorScan.active]
    split_ifs <;> first | omega | simp

/-- In the combined pass the chosen edge changes sides once, in ascending
order. When the interval has odd length, its central edge is disabled. -/
def side (both : Bool) (l h d : ℕ) := both && decide (l+h ≤ 2*d)
def enabled (both : Bool) (l h d : ℕ) := halfEnabled (side both l h d) l h d

private theorem flags_run (both : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (m : Marked s R l h) (lh : l ≤ h) (hd : d < R)
    (move : e "mirrorBit" = d) :
    ∃ t, Runs D κ p e (flags both) s t ∧ Preserves s t ["tmp","B"] ∧
      t "tmp" 0 = if enabled both l h d then 1 else 0 := by
  have ra := enable_run (κ := κ) false b alloc m lh hd move
  let a := put s "tmp" 0 (if halfEnabled false l h d then 1 else 0)
  cases both
  · exact ⟨a,ra,(put_frame _ _ _ _).more (by simp),by simp [a,put,enabled,side]⟩
  · have ma : Marked a R l h := m.keep ((put_frame _ _ _ _).more (by simp [scratch]))
    have rc := enable_run (κ := κ) true b alloc ma lh hd move
    let c := put a "B" 0 (if halfEnabled true l h d then 1 else 0)
    have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
    have rt := Runs.add (s := c) (y := ptr "B") b.k ft ft (local_fits (by decide))
    refine ⟨_,.cons ra (.cons rc (.cons rt .nil)),?_,?_⟩
    · intro z hz; simp at hz; simp [Stripes.set,ptr,c,a,put,hz]
    · by_cases cut : l+h ≤ 2*d
      · have off : halfEnabled false l h d = false := by
          simp [halfEnabled,active,MirrorScan.active,show ¬ 2*d+1 < l+h by omega]
        simp [Stripes.set,Stripes.get,ptr,Index.eval,c,a,put,enabled,side,cut,off]
      · have off : halfEnabled true l h d = false := by
          simp [halfEnabled,active,MirrorScan.active,cut]
        simp [Stripes.set,Stripes.get,ptr,Index.eval,c,a,put,enabled,side,cut,off]

def scale (R l h d : ℕ) := 2^(3*R-(l+h)+d)
def increment (both : Bool) (R l h d : ℕ) :=
  (if enabled both l h d then scale R l h (d+1) else 0) + 1

private theorem prepare_run (both : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (m : Marked s R l h) (lh : l ≤ h) (hd : d < R)
    (move : e "mirrorBit" = d) (q : s "Q" 0 = (↑(scale R l h d) : ZMod D.q)) :
    ∃ t, Runs D κ p e (prepare both) s t ∧ Preserves s t ["Q","tmp","B"] ∧
      t "Q" 0 = (↑(scale R l h (d+1)) : ZMod D.q) ∧
      t "tmp" 0 = (↑(increment both R l h d) : ZMod D.q) := by
  have fq : FitsRef D κ p e (ptr "Q") := local_fits (by decide)
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  let a := put s "Q" 0 (↑(scale R l h (d+1)))
  have ra : Runs D κ p e (add (ptr "Q") (ptr "Q") (ptr "Q")) s a := by
    convert Runs.add (s := s) b.k fq fq fq using 1
    simp [a,Stripes.set,Stripes.get,ptr,Index.eval,q,scale,← Nat.add_assoc,pow_succ,mul_two]
  have ma : Marked a R l h := m.keep ((put_frame _ _ _ _).more (by simp [scratch]))
  obtain ⟨c,rc,fc,flag⟩ := flags_run (κ := κ) both b alloc ma lh hd move
  have cq : c "Q" 0 = (↑(scale R l h (d+1)) : ZMod D.q) := by
    rw [fc _ (by decide)]; simp [a,put]
  have cu : c "U" 0 = 1 := by rw [fc _ (by decide),ma.unit]
  let u := put c "tmp" 0 (if enabled both l h d then c "Q" 0 else 0)
  have ru : Runs D κ p e (.select (ptr "tmp") (ptr "tmp") (ptr "Q") (ptr "tmp")) c u := by
    convert Runs.sel (s := c) ft ft fq ft using 1
    cases he : enabled both l h d <;>
      simp [u,Stripes.set,Stripes.get,ptr,Index.eval,flag,he,active_one D]
  let t := put u "tmp" 0 (↑(increment both R l h d))
  have rt : Runs D κ p e (add (ptr "tmp") (ptr "tmp") (ptr "U")) u t := by
    convert Runs.add (s := u) (y := ptr "U") b.k ft ft (local_fits (by decide)) using 1
    cases he : enabled both l h d <;>
      simp [t,u,put,Stripes.set,Stripes.get,ptr,Index.eval,increment,he,cu,cq]
  refine ⟨t,.cons ra (.cons rc (.cons ru (.cons rt .nil))),?_,?_,?_⟩
  · intro z hz
    have old := fc z (by simp at hz; simp [hz])
    simp at hz
    simp [t,u,a,put,hz,old]
  · simp [t,u,put,cq]
  · simp [t,put]

def control (both : Bool) (l h d i : ℕ) := enabled both l h d && i.testBit (l+h-1-d)

/-- On an enabled round the counter is i*2^k+i with R ≤ k ≤ 3R.
The largest possible counter is below 2^(4R+1), hence below q. -/
private theorem extract (both : Bool) (b : Bounds D p e r R v) (lh : l ≤ h)
    (hr : h ≤ R) (hd : d < R) (hi : i < 2^R) :
    let z := (↑(i*increment both R l h d) : ZMod D.q).val
    (slice 1 (3*R) z : ZMod D.q) = BitPlanes.mask D (control both l h d) i ∧
    (slice 1 d z : ZMod D.q) = BitPlanes.plane D d i := by
  dsimp only
  cases he : enabled both l h d with
  | false =>
    have off := Nat.testBit_lt_two_pow (hi.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ 3*R by omega)))
    simp only [increment,he,Bool.false_eq_true,ite_false,zero_add,mul_one,
      BitPlanes.digit (hi.trans b.space),BitPlanes.plane,BitPlanes.mask,control,off,Bool.false_and,true_and]
  | true =>
    have dh : d < h := by simp [enabled,halfEnabled] at he; exact he.1
    let k := 3*R-(l+h)+(d+1)
    have hk : k ≤ 3*R := by unfold k; omega
    have kr : R ≤ k := by unfold k; omega
    have ik := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) kr)
    have small : i*2^k+i < D.q := by
      have h1 := Nat.mul_le_mul_right (2^k) hi
      rw [Nat.succ_mul,← pow_add] at h1
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show R+k+1 ≤ D.K by have := b.small; omega)
      rw [pow_succ] at h2
      unfold Dims.q
      omega
    have bit := bit_high ik hk i
    rw [show 3*R-k = l+h-1-d by unfold k; omega] at bit
    have eq : i*increment both R l h d = i*2^k+i := by
      rw [increment,ite_eq_left he,Nat.mul_add,mul_one]; rfl
    rw [eq,BitPlanes.digit small,BitPlanes.digit small]
    simp only [BitPlanes.plane,BitPlanes.mask,control,he,Bool.true_and,bit,bit_low ik (hd.trans_le kr),true_and]

private def result (both : Bool) (l h d : ℕ) (x : Mem D) : Mem D :=
  fun i => x (if d < h then (edge (side both l h d) l h d).read i else i)

private theorem choose (both : Bool) (l h d i : ℕ) (x : Mem D) :
    (if BitPlanes.mask D (control both l h d) i = 0 then x i else x (i ^^^ 2^d)) =
      result both l h d x i := by
  simp only [← ZMod.val_eq_zero,BitPlanes.canonical]
  by_cases dh : d < h
  · have eq : control both l h d i = (edge (side both l h d) l h d).mask i := by
      simp [control,enabled,halfEnabled,edge,dh]
    rw [eq]
    cases hc : (edge (side both l h d) l h d).mask i <;> simp [result,dh,Gate.read,hc]
    rfl
  · simp [result,dh,control,enabled,halfEnabled]

private def routed := ["B","Dg","H","X","wrap"]

private structure Cursor (s t : Bank D) (both : Bool) (R l h d j : ℕ) (x : Mem D) : Prop where
  frame : Preserves s t routed
  counter : t "B" 0 = (↑(j*increment both R l h d) : ZMod D.q)
  back : ∀ i < 2^R, t "wrap" (2^d+i) = x i
  done : Has (t "X") 0 j (result both l h d x)
  rest : ∀ i, j ≤ i → i < 2^R → t "X" i = x i

private theorem lane_run {both : Bool} (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (lh : l ≤ h) (hr : h ≤ R) (hd : d < R)
    (move : e "mirrorBit" = d) (atCell : e "c" = i) (hi : i < 2^R)
    (step : s "tmp" 0 = (↑(increment both R l h d) : ZMod D.q))
    (prev : Cursor s t both R l h d i x) :
    ∃ w, Runs D κ p e lane t w ∧ Cursor s w both R l h d (i+1) x := by
  have fb : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have fh : FitsRef D κ p e (ptr "H") := local_fits (by decide)
  have fg : FitsRef D κ p e (ptr "Dg") := local_fits (by decide)
  have idx (z : String) : (cell z).idx.eval κ e = i := by
    simp [cell,Index.eval,Size.eval,atCell]
  have fit (z : String) (hz : z ∈ localNames) : FitsRef D κ p e (cell z) := by
    unfold FitsRef
    rw [idx]
    exact ⟨hi.trans_le (b.toRoom.fits hz),by decide⟩
  have ia : ahead.idx.eval κ e = 2^d+i := by
    simp [ahead,cell,Index.eval,Size.eval,move,atCell]
  have fa : FitsRef D κ p e ahead := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    unfold FitsRef
    rw [ia]
    exact ⟨show 2^d+i+1 ≤ 3*span p by omega,by decide⟩
  obtain ⟨ctrl,dir⟩ := extract both b lh hr hd hi
  let c := put t "Dg" 0 (BitPlanes.mask D (control both l h d) i)
  have rc := Runs.bit (s := t) (i := top) b.k fg fb
  rw [show top.eval κ e = 3*R by simp [top,Size.eval,b.address],
    show Stripes.get t κ e (ptr "B") = _ from prev.counter,ctrl] at rc
  let u := put c "H" 0 (BitPlanes.plane D d i)
  have ru := Runs.bit (s := c) (i := "mirrorBit") b.k fh fb
  rw [show Size.eval κ e "mirrorBit" = d from move,
    show Stripes.get c κ e (ptr "B") = _ from prev.counter,dir] at ru
  let a := put u "H" 0 (x (i ^^^ 2^d))
  have ra : Runs D κ p e (.select (ptr "H") (ptr "H") (cell "wrap") ahead) u a := by
    have run := Runs.sel (s := u) fh fh (fit "wrap" (by decide)) fa
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,idx,ia] at run
    change Runs _ _ _ _ _ _ (put u "H" 0
      (if u "H" 0 = 0 then u "X" (2^d+i) else u "wrap" i)) at run
    have ht : u "H" 0 = 0 ↔ i.testBit d = false := by
      rw [show u "H" 0 = BitPlanes.plane D d i by simp [u,put],← ZMod.val_eq_zero,
        BitPlanes.plane,BitPlanes.canonical]
      cases i.testBit d <;> decide
    rw [if_congr ht rfl rfl] at run
    have hn := BitStage.flip_lt hd hi
    cases hbit : i.testBit d with
    | false =>
      rw [BitStage.flip_up hbit,Nat.add_comm i] at hn
      have val : u "X" (2^d+i) = x (i ^^^ 2^d) := by
        rw [BitStage.flip_up hbit,Nat.add_comm i]
        exact prev.rest (2^d+i) (Nat.le_add_left _ _) hn
      rw [ite_eq_left hbit,val] at run
      exact run
    | true =>
      have val : u "wrap" i = x (i ^^^ 2^d) := by
        have z := prev.back _ hn
        rw [BitStage.flip_down hbit] at z
        exact z
      rw [ite_eq_right (by simp [hbit] : ¬ i.testBit d = false),val] at run
      exact run
  let z := put a "X" i (result both l h d x i)
  have rz : Runs D κ p e (.select (cell "X") (ptr "Dg") (ptr "H") (cell "X")) a z := by
    have fx := fit "X" (by decide)
    have run := Runs.sel (s := a) fx fg fh fx
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,idx] at run
    change Runs _ _ _ _ _ _ (put a "X" i (if a "Dg" 0 = 0 then a "X" i else a "H" 0)) at run
    rw [show a "Dg" 0 = BitPlanes.mask D (control both l h d) i by simp [a,u,c,put],
      show a "X" i = x i from prev.rest i le_rfl hi,
      show a "H" 0 = x (i ^^^ 2^d) by simp [a,put],choose] at run
    exact run
  let inc := increment both R l h d
  let w := put z "B" 0 (↑((i+1)*inc))
  have rw' : Runs D κ p e (add (ptr "B") (ptr "B") (ptr "tmp")) z w := by
    have inc' : t "tmp" 0 = (↑inc : ZMod D.q) := by rw [prev.frame _ (by decide),step]
    convert Runs.add (s := z) b.k fb fb ft using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,w,z,a,u,c,put,prev.counter,inc',inc,add_mul]
  refine ⟨w,.cons rc (.cons ru (.cons ra (.cons rz (.cons rw' .nil)))),?_,?_,?_,?_,?_⟩
  · intro name hn
    have old := prev.frame name hn
    simp [routed] at hn
    simp [w,z,a,u,c,put,hn,old]
  · simp [w,put,inc]
  · exact prev.back
  · intro j hj
    by_cases he : j = i
    · simp [w,z,put,he]
    · simpa [w,z,a,u,c,put,he] using prev.done j (by omega)
  · intro j hj hj'
    simp [w,z,a,u,c,put,show j ≠ i by omega,prev.rest j (by omega) hj']

private theorem route_run (both : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (lh : l ≤ h) (hr : h ≤ R) (hd : d < R)
    (move : e "mirrorBit" = d) (step : s "tmp" 0 = (↑(increment both R l h d) : ZMod D.q))
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e route s t ∧ Preserves s t routed ∧
      Has (t "X") 0 (2^R) (result both l h d x) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have fw : FitsRef D κ p e (ptr "wrap" (.pow2 "mirrorBit")) (2^R) := by
    change 2^(e "mirrorBit")+0+2^R ≤ 3*span p ∧ 0 < 2^R
    rw [move]
    exact ⟨by omega,Nat.two_pow_pos R⟩
  have fx : FitsRef D κ p e (ptr "X") (2^R) :=
    ⟨by change 0+2^R ≤ 3*span p; omega,Nat.two_pow_pos R⟩
  let a := writeRange s "wrap" (2^d) (2^R) (s "X")
  have ra : Runs D κ p e (.copy (ptr "wrap" (.pow2 "mirrorBit")) (ptr "X") "F") s a := by
    simpa [a,ptr,Index.eval,Size.eval,move] using
      Runs.copy (s := s) (sz := "F") b.f fw fx
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rc := Runs.sub (s := a) (z := ptr "B") b.k (local_fits (by decide)) fu fu
  rw [sub_self] at rc
  let c := put a "B" 0 0
  have init : Cursor s c both R l h d 0 x := by
    refine ⟨?_,by simp [c,put],?_,fun _ hi => False.elim (by omega),?_⟩
    · intro name hn; simp [routed] at hn; simp [c,put,a,writeRange,hn]
    · intro i hi
      simpa [c,put,a,writeRange,hi] using input i hi
    · intro i _ hi
      simpa [c,put,a,writeRange] using input i hi
  have run : ∃ t, Runs D κ p e (.loop "c" "F" lane) c t ∧ Cursor s t both R l h d (2^R) x := by
    refine Runs.loop_inv (I := fun j w => Cursor s w both R l h d j x) b.f init ?_
    intro i hi w prev
    exact lane_run (b.bind "c" i) alloc lh hr hd (by simp [bindVar,move])
      (by simp [bindVar]) hi step prev
  obtain ⟨t,rt,ht⟩ := run
  exact ⟨t,.cons ra (.cons rc (.cons rt .nil)),ht.frame,ht.done⟩

private theorem round_run (both : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (m : Marked s R l h) (lh : l ≤ h) (hr : h ≤ R)
    (hd : d < R) (move : e "mirrorBit" = d)
    (q : s "Q" 0 = (↑(scale R l h d) : ZMod D.q)) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (round both) s t ∧ Preserves s t scratch ∧
      t "Q" 0 = (↑(scale R l h (d+1)) : ZMod D.q) ∧
      Has (t "X") 0 (2^R) (fun i => x (if d < h then (edge (side both l h d) l h d).read i else i)) := by
  obtain ⟨a,ra,fa,qa,step⟩ := prepare_run (κ := κ) both b alloc m lh hd move q
  obtain ⟨t,rt,ft,out⟩ := route_run (κ := κ) (x := x) both b alloc lh hr hd move step
    (by rw [fa _ (by decide)]; exact input)
  refine ⟨t,.cons ra (.cons rt .nil),(fa.chain ft).more (by simp [scratch,routed]),?_,out⟩
  rw [ft _ (by decide),qa]

def path (both : Bool) (l h n : ℕ) :=
  (List.range n).map fun d => edge (side both l h d) l h d

private theorem upper_idle (cut : 2*n ≤ l+h) (j : ℕ) :
    FlatFFT.pull (edges true l h n) j = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : FlatFFT.pull (edges true l h (n+1)) j =
        FlatFFT.pull (edges true l h n) ((edge true l h n).read j) := by
      simp [edges,List.range_succ,FlatFFT.pull]
    have off : (edge true l h n).read j = j := by
      simp [Gate.read,edge,active,MirrorScan.active,show ¬ l+h ≤ 2*n by omega]
    rw [step,off,ih (by omega)]

/-- Before the midpoint all upper edges are identity. From the midpoint
onward all lower edges are identity. Deleting these idle edges preserves
the exact order of the other edges, including their pull direction. -/
theorem combined (l h n j : ℕ) :
    FlatFFT.pull (path true l h n) j =
      FlatFFT.pull (edges false l h n) (FlatFFT.pull (edges true l h n) j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have step (high : Bool) (i : ℕ) : FlatFFT.pull (edges high l h (n+1)) i =
        FlatFFT.pull (edges high l h n) ((edge high l h n).read i) := by
      simp [edges,List.range_succ,FlatFFT.pull]
    have next : FlatFFT.pull (path true l h (n+1)) j =
        FlatFFT.pull (path true l h n) ((edge (side true l h n) l h n).read j) := by
      simp [path,List.range_succ,FlatFFT.pull]
    rw [next,ih,step false]
    by_cases cut : l+h ≤ 2*n
    · have off (i : ℕ) : (edge false l h n).read i = i := by
        simp [Gate.read,edge,active,MirrorScan.active,show ¬ 2*n+1 < l+h by omega]
      rw [off,step true,show side true l h n = true by simp [side,cut]]
    · have off : (edge true l h n).read j = j := by
        simp [Gate.read,edge,active,MirrorScan.active,cut]
      rw [step true,off,upper_idle (by omega : 2*n ≤ l+h),upper_idle (by omega : 2*n ≤ l+h),
        show side true l h n = false by simp [side,cut]]

/-- The last R-h rounds execute the same route with an all-zero control plane. -/
theorem sweep_run (both : Bool) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (m : Marked s R l h) (lh : l ≤ h) (hr : h ≤ R)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (sweep both) s t ∧ Preserves s t scratch ∧
      Has (t "X") 0 (2^R) (fun i => x (FlatFFT.pull (path both l h h) i)) := by
  let a := put s "Q" 0 (s "R" 0)
  have ra : Runs D κ p e (.copy (ptr "Q") (ptr "R") 1) s a :=
    Runs.copy_one (local_fits (by decide)) (local_fits (by decide))
  let I (d : ℕ) (w : Bank D) := Preserves s w scratch ∧
    w "Q" 0 = (↑(scale R l h d) : ZMod D.q) ∧
    Has (w "X") 0 (2^R) (fun i => x (FlatFFT.pull (path both l h (min d h)) i))
  have init : I 0 a := by
    refine ⟨(put_frame _ _ _ _).more (by simp [scratch]),?_,?_⟩
    · simp [a,put,scale,m.seed]
    · simpa [a,put,path,FlatFFT.pull] using input
  suffices result : ∃ t, Runs D κ p e (.loop "mirrorBit" "lgF" (round both)) a t ∧ I R t by
    obtain ⟨t,rt,ft,_,out⟩ := result
    rw [min_eq_right hr] at out
    exact ⟨_,.cons ra (.cons rt .nil),ft,out⟩
  refine Runs.loop_inv (I := I) b.address init ?_
  rintro d hd w ⟨fw,qw,xw⟩
  obtain ⟨t,rt,ft,qt,xt⟩ := round_run (κ := κ) both (b.bind "mirrorBit" d) alloc
    (m.keep fw) lh hr hd (by simp [bindVar]) qw xw
  refine ⟨t,rt,fw.again ft,qt,?_⟩
  intro j hj
  rw [xt j hj]
  by_cases dh : d < h
  · simp [dh,min_eq_left dh.le,path,List.range_succ,FlatFFT.pull]
  · simp [dh,min_eq_right (show h ≤ d by omega),min_eq_right (show h ≤ d+1 by omega)]

/-- Both endpoints are bank words. Only the input prefix, unit and those
two words constrain the initial bank. Every padded cell is covered. -/
theorem runs (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (lo : s "mid" 0 = (↑l : ZMod D.q))
    (hi : s "period" 0 = (↑h : ZMod D.q)) (pos : 0 < l) (lh : l ≤ h) (hr : h ≤ R)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPack.moves R (RangeMirror.gates l h) x) := by
  obtain ⟨a,ra,fa,ma⟩ := setup_run (κ := κ) b alloc hu lo hi pos lh hr
  obtain ⟨u,ru,fu,xu⟩ := sweep_run (κ := κ) (x := x) true b alloc ma lh hr
    (by rw [fa _ (by decide)]; exact input)
  obtain ⟨t,rt,ft,xt⟩ := sweep_run (κ := κ) false b alloc (ma.keep fu) lh hr xu
  refine ⟨t,.cons ra (.cons ru (.cons rt .nil)),
    (fa.chain (fu.again ft)).more (by simp [changes,scratch]),?_⟩
  intro j hj
  rw [xt j hj,FlatPack.moves_at (RangeMirror.gates_legal hr) x hj,RangeMirror.gates_eq]
  have last : path false l h h = edges false l h h := rfl
  simp only [combined,last,RangeMirror.address,RangeMirror.schedule,FlatPack.pull_append]

/-- The same node implements the inverse packed relocation. -/
theorem runs_reverse (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (lo : s "mid" 0 = (↑l : ZMod D.q))
    (hi : s "period" 0 = (↑h : ZMod D.q)) (pos : 0 < l) (lh : l ≤ h) (hr : h ≤ R)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPack.moves R (RangeMirror.gates l h).reverse x) := by
  obtain ⟨t,rt,ft,out⟩ := runs (κ := κ) b alloc hu lo hi pos lh hr input
  refine ⟨t,rt,ft,?_⟩
  intro j hj
  rw [RangeMirror.moves_reverse hr x hj,out j hj]

/-- Block and column coordinates are preserved, even for n = 0. -/
theorem runs_rows (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (lo : s "mid" 0 = (↑l : ZMod D.q))
    (hi : s "period" 0 = (↑(l+n) : ZMod D.q)) (pos : 0 < l) (hr : l+n ≤ R)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      ∀ j k i, k < 2^n → i < 2^l → (j*2^n+k)*2^l+i < 2^R →
        t "X" ((j*2^n+k)*2^l+i) = x ((j*2^n+rev n k)*2^l+i) := by
  obtain ⟨t,rt,ft,out⟩ := runs (κ := κ) b alloc hu lo hi pos (by omega) hr input
  refine ⟨t,rt,ft,?_⟩
  intro j k i hk hi hf
  have val := out _ hf
  rw [zero_add,FlatPack.moves_at (RangeMirror.gates_legal hr) x hf,
    RangeMirror.gates_eq,RangeMirror.address_block j hk hi] at val
  exact val

theorem kept (frame : Preserves s t changes) : Sweep.Kept s t :=
  ⟨congrFun (frame _ (by decide)) 0,frame _ (by decide),
    fun side => by cases side <;> exact frame _ (by decide)⟩

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Word interval reversal"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: "mid" :: "period" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"WordMirror",["X","U","mid","period"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hS : 0 < S) (κ : ℕ) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) ∧
    Sweep.L S κ ≤ span (Sweep.arena S κ) :=
  ⟨Bounds.of_dims hS rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le⟩

/-- The clock pays four unit movements per tick, including both uses of L
in the initial select. Each of the two standalone paints pays two. -/
def initial (K R : Size) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let paint := AdaptiveMarks.Cost.angleCost K R
  let body := sel+(ar+(ar+sel)) + (1+2*K+2*K+2*K+2*K)
  paint+(paint+(ar+(ar+(K+(3*R)*body))))

/-- The snapshot destination and the forward read each have nonlinear
offsets. Inside the lane loop, all four moving references have stride one. -/
def perBit (both : Bool) (F K R : Size) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let flagsCost := if both then ar+(ar+ar) else ar
  let prep := ar+(flagsCost+(sel+ar))
  let digit := fun j : Size => (K+1+(j+1*j))+(K+K)
  let body := digit (3*R)+(digit R+(sel+(sel+ar)))
  let routeCost := F*K+(ar+F*(body+(1+2*K+2*K+2*K+2*K)))
  let full := (3*F)*K
  let low := 1+2*K+2*(2*K)
  let heads := if both then low+2*(2*K)+2*K else low
  (prep+routeCost) + (heads+full+full)

def expanded (F K R : Size) :=
  let pass := fun both => K+R*perBit both F K R
  initial K R + (pass true + pass false)

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem initial_eval (K R : Size) (κ : ℕ) :
    (initial K R).evalK κ =
      43*K.evalK κ+2+R.evalK κ*(120*K.evalK κ+7) := by
  simp only [initial,AdaptiveMarks.Cost.angleCost,Size.evalK,Size.eval]
  ring

private theorem perBit_eval (both : Bool) (F K R : Size) (κ : ℕ) :
    (perBit both F K R).evalK κ =
      (if both then 40 else 26)*K.evalK κ+1+F.evalK κ*(33*K.evalK κ+3+8*R.evalK κ) := by
  cases both <;> simp only [perBit,Bool.false_eq_true,
    ite_false,ite_true,Size.evalK,Size.eval] <;> ring

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ =
      45*K+2+R*(186*K+9)+2*R*F*(33*K+3+8*R) := by
  have calcWork (F K R : Size) : (expanded F K R).evalK κ =
      45*K.evalK κ+2+R.evalK κ*(186*K.evalK κ+9)+
      2*R.evalK κ*F.evalK κ*(33*K.evalK κ+3+8*R.evalK κ) := by
    change (initial K R).evalK κ +
      (K.evalK κ+R.evalK κ*(perBit true F K R).evalK κ +
       (K.evalK κ+R.evalK κ*(perBit false F K R).evalK κ)) = _
    rw [initial_eval,perBit_eval,perBit_eval]
    simp only [Bool.false_eq_true,ite_true,ite_false]
    ring
  rw [work_expanded]
  exact calcWork _ _ _

theorem bounds (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    66*R*F*K ≤ (node.work (program S)).evalK κ ∧
    (node.work (program S)).evalK κ ≤ 71*R*F*K := by
  rw [exact_work]
  let F := Sweep.L S κ
  let K := (dims S κ).K
  let R := Sweep.R S κ
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hf : 256 ≤ F := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have start : 45*K+2+R*(186*K+9) ≤ R*F*K := by
    have lower := Nat.mul_le_mul_right K (Nat.mul_le_mul_left R hf)
    have first := Nat.mul_le_mul_right K hr
    have loop := Nat.mul_le_mul_left R (show 186*K+9 ≤ 187*K by omega)
    ring_nf at lower loop first ⊢
    omega
  have body := Nat.mul_le_mul_left (2*R*F) (show 33*K+3+8*R ≤ 35*K by omega)
  constructor
  · exact le_trans (by ring_nf; omega : 66*R*F*K ≤ 2*R*F*(33*K+3+8*R)) (Nat.le_add_left _ _)
  · exact (Nat.add_le_add start body).trans (by unfold R F K; ring_nf; omega)

theorem work_order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,4⟩ := by
  have order : IsTheta (Sweep.addrBits S).evalK ⟨0,1⟩ := by
    unfold Sweep.addrBits Sweep.bound
    generalize addr S = n
    cases n <;> apply Size.order_sound <;> rfl
  have base : IsTheta (fun κ => Sweep.R S κ * Sweep.L S κ * (dims S κ).K) ⟨3,4⟩ :=
    (order.mul (Sweep.memory_order S)).congr fun _ => (Nat.mul_assoc _ _ _).symm
  obtain ⟨c,k,hc,H⟩ := base
  refine ⟨71*c,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨up,lo⟩ := H κ hκ
  obtain ⟨left,right⟩ := bounds S κ
  constructor
  · exact right.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 71 up)
  · apply lo.trans
    apply Nat.mul_le_mul (by omega : c ≤ 71*c)
    rw [mul_assoc 66,mul_assoc 66] at left
    dsimp only
    omega

theorem scratch_exact (S κ : ℕ) :
    let g := program S
    ((g.buffers.filter (fun b => b.name != "X" && b.name != "U" &&
      b.name != "mid" && b.name != "period")).map fun b =>
        b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum =
      30 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+(a+(a+(a+0))))))))) = _
  unfold a
  ring

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordMirror
