import PE.ExpLUT.FFTDriver
import PE.ExpLUT.FlatPass
import PE.ExpLUT.ShiftScan

/-!
# Unary FFT boundaries from a word

Only the current public exponent is read from the stack. Each marker
starts at offset F. A countdown reaching zero sets the next cell to one,
and a nonzero countdown propagates the preceding cell. The countdown
may wrap after the boundary. No address depends on its value.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.AdaptiveMarks

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds)
open FlatTree (Shape)

variable {D : Dims} {κ r R v d w n i : ℕ} {p : Plan} {e : Env} {s t : Bank D}

def Mask (s : Bank D) (z : String) (R b : ℕ) : Prop :=
  ∀ i ≤ 2*R+1, s z (2^R+i) = if b ≤ i then 1 else 0

private theorem limit (h : Bounds D p e r R v) : 2*R+1 < 2^R := by
  have hr : 4 ≤ R := by have := h.spare; omega
  clear h
  induction R, hr using Nat.le_induction with
  | base => decide
  | succ R hr ih => rw [pow_succ]; omega

private theorem latch (h : Bounds D p e r R v) (hd : d ≤ R) (hi : i < 2*R+1) :
    (if (↑d : ZMod D.q) - ↑(i+1 : ℕ) = 0 then 1 else
        if d ≤ i then 1 else 0) = (if d ≤ i+1 then 1 else 0 : ZMod D.q) := by
  have lim := (limit h).trans h.space
  have eq : (↑d : ZMod D.q) - ↑(i+1 : ℕ) = 0 ↔ d = i+1 := by
    rw [sub_eq_zero]
    refine ⟨fun he => ?_,fun he => congrArg _ he⟩
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show d < D.q by omega),
      Nat.mod_eq_of_lt (show i+1 < D.q by omega)] at this
  rw [if_congr eq rfl rfl]
  split_ifs <;> first | rfl | omega

private structure Progress (s t : Bank D) (z : String) (R b i : ℕ) : Prop where
  frame : Preserves s t ["tmp",z]
  count : t "tmp" 0 = (↑b : ZMod D.q) - ↑i
  cells : ∀ k ≤ i, t z (2^R+k) = if b ≤ k then 1 else 0
  before : ∀ k < 2^R, t z k = s z k

private theorem step {z : String} (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hz : z ∈ localNames) (zu : z ≠ "U") (zt : z ≠ "tmp")
    (hd : d ≤ R) (hi : i < 2*R+1) (prev : Progress s t z R d i) :
    ∃ u, Runs D κ p (bindVar e "mark" i) (tick z) t u ∧ Progress s u z R d (i+1) := by
  let a := bindVar e "mark" i
  have hk := (h.bind "mark" i).k
  have ht : FitsRef D κ p a (ptr "tmp") := local_fits (by decide)
  have un : FitsRef D κ p a (ptr "U") := local_fits (by decide)
  have unit : t "U" 0 = 1 := by rw [prev.frame _ (by simp [Ne.symm zu]),hu]
  let val : ZMod D.q := ↑d - ↑(i+1 : ℕ)
  let b := put t "tmp" 0 val
  have rb : Runs D κ p a (sub (ptr "tmp") (ptr "tmp") (ptr "U")) t b := by
    convert Runs.sub (s := t) hk ht ht un using 1
    simp [b,val,Stripes.set,Stripes.get,ptr,Index.eval,prev.count,unit,sub_sub]
  let x := cell z "mark" "F"
  let y := cell z "mark" (.add "F" 1)
  have ix : x.idx.eval κ a = 2^R+i := by simp [x,cell,Index.eval,Size.eval,a,bindVar,h.f]
  have iy : y.idx.eval κ a = 2^R+(i+1) := by
    simp [y,cell,Index.eval,Size.eval,a,bindVar,h.f]; omega
  have bound := limit h
  have fx : FitsRef D κ p a x := by
    change x.idx.eval κ a + 1 ≤ cap D p z ∧ _
    rw [ix,cap_local hz]; omega
  have fy : FitsRef D κ p a y := by
    change y.idx.eval κ a + 1 ≤ cap D p z ∧ _
    rw [iy,cap_local hz]; omega
  let u := put b z (2^R+(i+1)) (if d ≤ i+1 then 1 else 0)
  have ru : Runs D κ p a (.select y (ptr "tmp") x (ptr "U")) b u := by
    have sel := Runs.sel (s := b) fy ht fx un
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,ix,iy] at sel
    change Runs _ _ _ _ _ _ (put b z (2^R+(i+1))
      (if b "tmp" 0 = 0 then b "U" 0 else b z (2^R+i))) at sel
    have old : b z (2^R+i) = if d ≤ i then 1 else 0 := by
      rw [show b z = t z from Function.update_of_ne zt _ _,prev.cells i le_rfl]
    rw [old, show b "tmp" 0 = val by simp [b,put], show b "U" 0 = 1 from unit,
      latch h hd hi] at sel
    exact sel
  refine ⟨u,.cons rb (.cons ru .nil),prev.frame.again
    ((put_frame _ _ _ _).chain (put_frame _ _ _ _)),?_,?_,?_⟩
  · simp [u,b,put,Ne.symm zt,val]
  · intro k hk'
    rcases lt_or_eq_of_le hk' with hb|rfl
    · simp [u,b,put,zt,show k ≠ i+1 by omega,prev.cells k (by omega)]
    · simp [u,put]
  · intro k hk'
    simp [u,b,put,zt,show k ≠ 2^R+(i+1) by omega,prev.before k hk']

theorem paint_run {z src : String} (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hz : z ∈ localNames) (zu : z ≠ "U") (zt : z ≠ "tmp")
    (hs : src ∈ localNames) (word : s src 0 = (↑d : ZMod D.q)) (pos : 0 < d) (hd : d ≤ R) :
    ∃ t, Runs D κ p e (paint z src) s t ∧ Preserves s t ["tmp",z] ∧
      Mask t z R d ∧ ∀ k < 2^R, t z k = s z k := by
  let a := put s "tmp" 0 (↑d)
  let b := put a z (2^R) 0
  have ra : Runs D κ p e (.copy (ptr "tmp") (ptr src) 1) s a := by
    convert Runs.copy_one (s := s) (z := ptr "tmp") (x := ptr src)
      (local_fits (by decide)) (local_fits hs) using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,a,word]
  have f : FitsRef D κ p e (ptr z "F") := by
    change e "F"+0+1 ≤ cap D p z ∧ _
    rw [cap_local hz,h.f]; have := Nat.two_pow_pos R; omega
  have un : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rb : Runs D κ p e (sub (ptr z "F") (ptr "U") (ptr "U")) a b := by
    convert Runs.sub (s := a) h.k f un un using 1
    simp [Stripes.set,ptr,Index.eval,Size.eval,b,h.f]
  have init : Progress s b z R d 0 := by
    refine ⟨(put_frame _ _ _ _).chain (put_frame _ _ _ _),?_,?_,?_⟩
    · simp [b,a,put,Ne.symm zt]
    · intro k hk
      simp [Nat.eq_zero_of_le_zero hk,b,put,not_le.mpr pos]
    · intro k hk
      simp [b,a,put,zt,hk.ne]
  have size : Size.eval κ e (.add (.mul 2 "lgF") 1) = 2*R+1 := by simp [Size.eval,h.address]
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := fun j u => Progress s u z R d j) size init
    (fun _ hi _ prev => step h alloc hu hz zu zt hd hi prev)
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),ht.frame,ht.cells,ht.before⟩

structure Words (s : Bank D) (w n : ℕ) : Prop where
  cols : s "mid" 0 = (↑w : ZMod D.q)
  rows : s "period" 0 = (↑n : ZMod D.q)
  total : s "block" 0 = (↑(w+n) : ZMod D.q)

theorem decode_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = (↑d : ZMod D.q)) (hd : d < D.q) :
    ∃ t, Runs D κ p e decode s t ∧ Preserves s t ["mid","period","block"] ∧
      Words t (d/2+d%2+2) (d/2+1) := by
  let lo : ZMod D.q := ↑(d%2)
  let q : ZMod D.q := ↑(d/2)
  let a := put s "mid" 0 lo
  let b := put a "period" 0 (↑d-lo)
  let c := put b "period" 0 q
  let f := put c "period" 0 (q+1)
  let g := put f "mid" 0 (lo+(q+1))
  let l := put g "mid" 0 (lo+(q+1)+1)
  let u := put l "block" 0 (lo+(q+1)+1+(q+1))
  have fm : FitsRef D κ p e (ptr "mid") := local_fits (by decide)
  have fp : FitsRef D κ p e (ptr "period") := local_fits (by decide)
  have fs : FitsRef D κ p e (ptr "spread") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have fb : FitsRef D κ p e (ptr "block") := local_fits (by decide)
  have ra : Runs D κ p e (low (ptr "mid") (ptr "spread")) s a := by
    convert Runs.bit (s := s) (i := 0) h.k fm fs using 1
    · rfl
    simp [Stripes.set,Stripes.get,ptr,Index.eval,Size.eval,a,lo,word,ZMod.val_natCast,
      Nat.mod_eq_of_lt hd,slice]
  have rb : Runs D κ p e (sub (ptr "period") (ptr "spread") (ptr "mid")) a b := by
    convert Runs.sub (s := a) h.k fp fs fm using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,b,a,put,word]
  have rc : Runs D κ p e (half (ptr "period") (ptr "period")) b c := by
    convert Runs.half (s := b) h.k fp fp using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,c,b,put,lo,q,half_even]
  have rf : Runs D κ p e (add (ptr "period") (ptr "period") (ptr "U")) c f := by
    convert Runs.add (s := c) h.k fp fp fu using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,f,c,b,a,put,hu]
  have rg : Runs D κ p e (add (ptr "mid") (ptr "mid") (ptr "period")) f g := by
    convert Runs.add (s := f) h.k fm fm fp using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,g,f,c,b,a,put]
  have rl : Runs D κ p e (add (ptr "mid") (ptr "mid") (ptr "U")) g l := by
    convert Runs.add (s := g) h.k fm fm fu using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,l,g,f,c,b,a,put,hu]
  have ru : Runs D κ p e (add (ptr "block") (ptr "mid") (ptr "period")) l u := by
    convert Runs.add (s := l) h.k fb fm fp using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,u,l,g,f,put]
  refine ⟨u,.cons ra (.cons rb (.cons rc (.cons rf (.cons rg (.cons rl (.cons ru .nil)))))),
    ?_,?_,?_,?_⟩
  · intro x hx
    simp at hx
    simp [u,l,g,f,c,b,a,put,hx]
  all_goals simp [u,l,g,f,put,lo,q]
  all_goals ring

def changes := ["mid","period","block","tmp","L","J"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

structure Ready (s : Bank D) (R w n : ℕ) : Prop extends Words s w n where
  lower : Mask s "L" R w
  upper : Mask s "J" R (w+n)

structure Result (s t : Bank D) (R w n : ℕ) : Prop extends Ready t R w n where
  frame : Preserves s t changes
  left : ∀ k < 2^R, t "L" k = s "L" k
  right : ∀ k < 2^R, t "J" k = s "J" k

theorem runs (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = (↑d : ZMod D.q)) (hd : d+3 ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R (d/2+d%2+2) (d/2+1) := by
  have lim := (limit h).trans h.space
  obtain ⟨a,ra,fa,wa⟩ := decode_run (κ := κ) h hu word (by omega)
  have ua : a "U" 0 = 1 := by rw [fa _ (by decide),hu]
  obtain ⟨b,rb,fb,ml,pl⟩ := paint_run (κ := κ) (z := "L") h alloc ua
    (by decide) (by decide) (by decide) (by decide) wa.cols (by omega) (by omega)
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),ua]
  have top : b "block" 0 = (↑(d/2+d%2+2+(d/2+1)) : ZMod D.q) := by
    rw [fb _ (by decide),wa.total]
  obtain ⟨t,rt,ft,mj,pj⟩ := paint_run (κ := κ) (z := "J") h alloc ub
    (by decide) (by decide) (by decide) (by decide) top (by omega) (by omega)
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),⟨⟨?_,?_,mj⟩,?_,?_,?_⟩⟩
  · constructor
    · rw [ft _ (by decide),fb _ (by decide),wa.cols]
    · rw [ft _ (by decide),fb _ (by decide),wa.rows]
    · rw [ft _ (by decide),top]
  · unfold Mask; rw [ft _ (by decide)]; exact ml
  · exact ((fa.chain fb).chain ft).more (by simp [changes])
  · intro k hk; rw [ft _ (by decide),pl k hk,fa _ (by decide)]
  · intro k hk; rw [pj k hk,fb _ (by decide),fa _ (by decide)]

theorem runs_split {β a : ℕ} (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = (↑(2*β+a) : ZMod D.q))
    (ha : a < 2) (hd : 2*β+a+3 ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R (β+a+2) (β+1) := by
  simpa only [show (2*β+a)/2 = β by omega,show (2*β+a)%2 = a by omega] using
    runs (κ := κ) h alloc hu word hd

theorem runs_leaf (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = 3) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R 4 2 := by
  exact runs (κ := κ) (d := 3) h alloc hu (by simpa using word) (by have := h.spare; omega)

theorem runs_grid (σ : Shape) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = (↑σ.e : ZMod D.q)) (hd : σ.e+3 ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R (FlatPass.cols σ) (FlatPass.rows σ) := by
  have hc : FlatPass.cols σ = σ.e/2+σ.e%2+2 := by
    unfold FlatPass.cols CoeffFFT.nextExp; omega
  rw [hc]
  exact runs h alloc hu word hd

/-! ## Physical levels

The J flag at six recognizes a leaf on the domain d ≥ 3. Otherwise
L minus J selects precisely the physical bits w through w+n-1.
V[i] counts earlier selected bits. At a selected bit it is the
zero-based logical level. The entry V[R] is the number selected.
-/

def emit : Node := .seq [
  .select (cell "A" "physical") (ptr "J" (.add "F" 6))
    (cell "J" "physical" "F") (cell "L" "physical" "F"),
  sub (cell "A" "physical") (cell "A" "physical") (cell "J" "physical" "F"),
  add (cell "V" "physical" 1) (cell "V" "physical") (cell "A" "physical")]

def levels : Node := .seq [
  sub (ptr "V") (ptr "U") (ptr "U"),
  .loop "physical" "lgF" emit]

def active (w n i : ℕ) : Prop := 6 < w+n ∧ w ≤ i ∧ i < w+n

instance (w n i : ℕ) : Decidable (active w n i) := by unfold active; infer_instance

def rank (w n i : ℕ) := if 6 < w+n then min (i-w) n else 0

theorem rank_step (w n i : ℕ) :
    rank w n (i+1) = rank w n i + if active w n i then 1 else 0 := by
  unfold rank active
  split_ifs <;> omega

structure Levels (s : Bank D) (w n k : ℕ) : Prop where
  flags : ∀ i < k, s "A" i = if active w n i then 1 else 0
  ranks : ∀ i ≤ k, s "V" i = (↑(rank w n i) : ZMod D.q)

theorem Levels.selected (h : Levels s w n R) (hr : w+n ≤ R)
    (ha : 6 < w+n) {j : ℕ} (hj : j < n) :
    s "A" (w+j) = 1 ∧ s "V" (w+j) = (↑j : ZMod D.q) := by
  rw [h.flags _ (by omega),h.ranks _ (by omega)]
  simp [active,rank,ha,hj,min_eq_left hj.le]

theorem Levels.count (h : Levels s w n R) (hr : w+n ≤ R) :
    s "V" R = if 6 < w+n then (↑n : ZMod D.q) else 0 := by
  rw [h.ranks _ le_rfl,rank,min_eq_right (by omega : n ≤ R-w)]
  split <;> simp

private theorem delta (D : Dims) (w n i : ℕ) :
    (let j : ZMod D.q := if w+n ≤ i then 1 else 0
     let l : ZMod D.q := if w ≤ i then 1 else 0
     let leaf : ZMod D.q := if w+n ≤ 6 then 1 else 0
     (if leaf = 0 then l else j) - j) =
      (if active w n i then 1 else 0 : ZMod D.q) := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  dsimp only
  unfold active
  split_ifs <;> first | omega | simp_all

private theorem emit_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ready : Ready s R w n) (hi : i < R) (prev : Levels s w n i) :
    ∃ t, Runs D κ p (bindVar e "physical" i) emit s t ∧
      Preserves s t ["A","V"] ∧ Levels t w n (i+1) := by
  let a := bindVar e "physical" i
  have hk := (h.bind "physical" i).k
  have bound := limit h
  have hr := h.spare
  have fit (z : String) (base : Size) (hz : z ∈ localNames) (hb : base.eval κ a ≤ 2^R) :
      FitsRef D κ p a (cell z "physical" base) := by
    have ix : (cell z "physical" base).idx.eval κ a = base.eval κ a + i := by
      simp [cell,Index.eval,Size.eval,a,bindVar]
    unfold FitsRef
    change (cell z "physical" base).idx.eval κ a + 1 ≤ cap D p z ∧ _
    rw [ix,cap_local hz]
    omega
  have base : Size.eval κ a "F" ≤ 2^R := by simp [a,Size.eval,bindVar,h.f]
  have fa := fit "A" 0 (by decide) (Nat.zero_le _)
  have fv := fit "V" 0 (by decide) (Nat.zero_le _)
  have fn := fit "V" 1 (by decide) (Nat.two_pow_pos _)
  have fl := fit "L" "F" (by decide) base
  have fj := fit "J" "F" (by decide) base
  have fs : FitsRef D κ p a (ptr "J" (.add "F" 6)) := by
    change a "F"+6+0+1 ≤ 3 * span p ∧ _
    change a "F" ≤ 2^R at base
    omega
  let v : ZMod D.q := if s "J" (2^R+6) = 0 then s "L" (2^R+i) else s "J" (2^R+i)
  let b := put s "A" i v
  let flag : ZMod D.q := if active w n i then 1 else 0
  let c := put b "A" i flag
  let t := put c "V" (i+1) (↑(rank w n (i+1)))
  have rb : Runs D κ p a (.select (cell "A" "physical") (ptr "J" (.add "F" 6))
      (cell "J" "physical" "F") (cell "L" "physical" "F")) s b := by
    convert Runs.sel (s := s) fa fs fj fl using 1
    simp [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,a,bindVar,h.f,b,v]
  have eq : v - s "J" (2^R+i) = flag := by
    unfold v
    rw [ready.upper 6 (by omega),ready.upper i (by omega),ready.lower i (by omega)]
    exact delta D w n i
  have rc : Runs D κ p a (sub (cell "A" "physical") (cell "A" "physical")
      (cell "J" "physical" "F")) b c := by
    convert Runs.sub (s := b) hk fa fa fj using 1
    simp [Stripes.set,Stripes.get,cell,Index.eval,Size.eval,bindVar,h.f,c,b,put,eq]
  have next : (↑(rank w n (i+1)) : ZMod D.q) = s "V" i + flag := by
    rw [rank_step,prev.ranks i le_rfl,Nat.cast_add]
    unfold flag; split <;> simp
  have rt : Runs D κ p a (add (cell "V" "physical" 1) (cell "V" "physical")
      (cell "A" "physical")) c t := by
    convert Runs.add (s := c) hk fn fv fa using 1
    simp [Stripes.set,Stripes.get,cell,Index.eval,Size.eval,bindVar,t,c,b,put,next,
      Nat.add_comm 1 i]
  refine ⟨t,.cons rb (.cons rc (.cons rt .nil)),?_,?_,?_⟩
  · intro z hz; simp at hz; simp [t,c,b,put,hz]
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · simp [t,c,b,put,hj'.ne,prev.flags j hj']
    · simp [t,c,put,flag]
  · intro j hj
    rcases lt_or_eq_of_le hj with hj'|rfl
    · simp [t,c,b,put,hj'.ne,prev.ranks j (by omega)]
    · simp [t,put]

theorem Ready.same {xs : List String} (ready : Ready s R w n) (f : Preserves s t xs)
    (hm : "mid" ∉ xs := by decide) (hp : "period" ∉ xs := by decide)
    (hb : "block" ∉ xs := by decide) (hl : "L" ∉ xs := by decide)
    (hj : "J" ∉ xs := by decide) : Ready t R w n := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [f _ hm,ready.cols]
  · rw [f _ hp,ready.rows]
  · rw [f _ hb,ready.total]
  · unfold Mask; rw [f _ hl]; exact ready.lower
  · unfold Mask; rw [f _ hj]; exact ready.upper

theorem levels_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ready : Ready s R w n) :
    ∃ t, Runs D κ p e levels s t ∧ Preserves s t ["A","V"] ∧ Levels t w n R := by
  let a := put s "V" 0 0
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have ra : Runs D κ p e (sub (ptr "V") (ptr "U") (ptr "U")) s a := by
    convert Runs.sub (s := s) (z := ptr "V") h.k (local_fits (by decide)) fu fu using 1
    simp [Stripes.set,a,ptr,Index.eval]
  let I := fun i (t : Bank D) => Preserves s t ["A","V"] ∧ Levels t w n i
  have init : I 0 a := by
    refine ⟨(put_frame _ _ _ _).more (by simp),fun _ hi => False.elim (by omega),?_⟩
    intro i hi
    simp [Nat.eq_zero_of_le_zero hi,a,put,rank]
  have step' : ∀ i < R, ∀ t, I i t → ∃ u, Runs D κ p (bindVar e "physical" i) emit t u ∧
      I (i+1) u := by
    rintro i hi t ⟨f,l⟩
    have same := ready.same f
    obtain ⟨u,ru,fu',lu⟩ := emit_run (κ := κ) h alloc same hi l
    exact ⟨u,ru,f.again fu',lu⟩
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := I) (sz := "lgF") h.address init step'
  exact ⟨t,.cons ra (.cons rt .nil),ht⟩

def schedule : Node := .seq [node,levels]

def scheduleChanges := changes ++ ["A","V"]

theorem schedule_run (σ : Shape) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = (↑σ.e : ZMod D.q)) (hd : σ.e+3 ≤ R) :
    ∃ t, Runs D κ p e schedule s t ∧ Preserves s t scheduleChanges ∧
      Ready t R (FlatPass.cols σ) (FlatPass.rows σ) ∧
      Levels t (FlatPass.cols σ) (FlatPass.rows σ) R ∧
      t "V" R = if 4 ≤ σ.e then (↑(FlatPass.rows σ) : ZMod D.q) else 0 := by
  obtain ⟨a,ra,ha⟩ := runs_grid (κ := κ) σ h alloc hu word hd
  obtain ⟨t,rt,ft,lt⟩ := levels_run (κ := κ) h alloc ha.toReady
  refine ⟨t,.cons ra (.cons rt .nil),ha.frame.chain ft,ha.toReady.same ft,lt,?_⟩
  have eq : FlatPass.cols σ + FlatPass.rows σ = σ.e+3 := by
    rw [add_comm,FlatPass.bits]
  simp only [lt.count (by omega),eq,show 6 < σ.e+3 ↔ 4 ≤ σ.e by omega]

/-- At any tick, including repeated visits to the bottom, the stack
suffices to recover the whole level schedule. -/
theorem stack_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hs : Sweep.History r 5 i s) :
    let σ := Sweep.level r i
    ∃ t, Runs D κ p e schedule s t ∧ Preserves s t scheduleChanges ∧
      Sweep.History r 5 i t ∧ Sweep.Kept s t ∧
      Ready t R (FlatPass.cols σ) (FlatPass.rows σ) ∧
      Levels t (FlatPass.cols σ) (FlatPass.rows σ) R ∧
      t "V" R = if i < FlatTree.depth r then (↑(FlatPass.rows σ) : ZMod D.q) else 0 := by
  have hd : (Sweep.level r i).e+3 ≤ R := by
    have := (Sweep.level_fits h.first i).valid
    have := h.depth
    omega
  have active_iff : 4 ≤ (Sweep.level r i).e ↔ i < FlatTree.depth r := by
    have := FlatTree.stopped r 5 (Sweep.height r i)
    unfold Sweep.level
    unfold Sweep.height at *
    omega
  obtain ⟨t,rt,ft,ready,ls,ct⟩ := schedule_run (κ := κ) _ h alloc hu (hs.head h.first) hd
  refine ⟨t,rt,ft,hs.same (ft _ (by decide)),?_,ready,ls,?_⟩
  · exact ⟨congrFun (ft _ (by decide)) 0,ft _ (by decide),fun b => by
      cases b <;> exact ft _ (by decide)⟩
  · simpa only [active_iff] using ct

theorem angles_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (ready : Ready s R w n) (hn : 0 < n) (hr : n ≤ R) :
    ∃ t, Runs D κ p e angles s t ∧ Preserves s t ["tmp","O"] ∧
      Ready t R w n ∧ Mask t "O" R n := by
  obtain ⟨t,rt,ft,ht,_⟩ := paint_run (κ := κ) (z := "O") h alloc hu
    (by decide) (by decide) (by decide) (by decide) ready.rows hn hr
  exact ⟨t,rt,ft,ready.same ft,ht⟩

/-! ## Optional compatibility with ShiftScan

The small markers alone suffice for indices through 2R+1. Clients
requiring the original ShiftScan.Marker contract can fill the tail
starting at F+R from a fresh bank of ones. All indices from F+R on
are above the lower threshold, regardless of the current tier.
-/

def extend : Node := .seq [
  Sweep.scanTo "L" .unit,
  Sweep.scanTo "R" (.sub "L" "L"),
  .copy (ptr "L" (.add "F" "lgF")) (ptr "L") "F"]

theorem extend_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (ready : Ready s R w n) (hw : w ≤ R) :
    ∃ t, Runs D κ p e extend s t ∧ Preserves s t ["R","L"] ∧ Ready t R w n ∧
      ShiftScan.Units t (2^R) ∧ ShiftScan.Marker t w (2^R) ∧
      Has (t "R") 0 (2^R) (BitPlanes.mask D (fun _ => false)) := by
  let F := 2^R
  let a := Sweep.writes s "L" F (fun _ => s "U" 0)
  let b := Sweep.writes a "R" F (fun j => a "L" j - a "L" j)
  let t := writeRange b "L" (F+R) F (b "L")
  have ra : Runs D κ p e (Sweep.scanTo "L" .unit) s a :=
    Sweep.scan_run _ h.toRoom (by decide) (by decide) (by simp [Sweep.LaneOp.sources])
  have rb : Runs D κ p e (Sweep.scanTo "R" (.sub "L" "L")) a b :=
    Sweep.scan_run _ h.toRoom (by decide) (by decide) (by simp [Sweep.LaneOp.sources,localNames])
  have lim : 2*R+1 < F := limit h
  have src : FitsRef D κ p e (ptr "L") F := by
    change 0+F ≤ 3 * span p ∧ 0 < F
    exact ⟨by rw [zero_add]; exact h.capacity,Nat.two_pow_pos _⟩
  have dst : FitsRef D κ p e (ptr "L" (.add "F" "lgF")) F := by
    change e "F"+e "lgF"+0+F ≤ 3 * span p ∧ 0 < F
    rw [h.f,h.address]
    unfold F at *
    omega
  have rt : Runs D κ p e (.copy (ptr "L" (.add "F" "lgF")) (ptr "L") "F") b t := by
    simpa [t,ptr,Index.eval,Size.eval,h.f,h.address,F] using
      Runs.copy (s := b) (sz := "F") h.f dst src
  have ft : Preserves s t ["R","L"] := by
    intro z hz
    simp at hz
    simp [t,b,a,writeRange,Sweep.writes,hz]
  have ones (k : ℕ) (hk : k < F) : b "L" k = 1 := by simp [b,a,Sweep.writes,hk,hu]
  have mark : ShiftScan.Marker t w F := by
    intro k hk
    by_cases hr : R ≤ k
    · have lt : F+k < F+R+F := by omega
      simp [t,writeRange,hr,lt,hw.trans hr,ones _ (show F+k-(F+R) < F by omega)]
    · have old : s "L" (F+k) = if w ≤ k then 1 else 0 := ready.lower k (by omega)
      simpa [t,b,a,writeRange,Sweep.writes,hr] using old
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),ft,⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,mark,?_⟩
  · rw [ft _ (by decide),ready.cols]
  · rw [ft _ (by decide),ready.rows]
  · rw [ft _ (by decide),ready.total]
  · exact fun k hk => mark k (by omega)
  · unfold Mask; rw [ft _ (by decide)]; exact ready.upper
  · intro k hk
    change k < F at hk
    simp [t,writeRange,show ¬ F+R ≤ k by omega,ones k hk]
  · intro k hk
    change k < F at hk
    simp [t,b,writeRange,Sweep.writes,hk,BitPlanes.mask]

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Runtime FFT boundaries"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := ("U" :: "spread" :: "R" :: "O" :: scheduleChanges).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [
    ⟨"Marks",["U","spread"],["L","J","period","mid","block"],node⟩,
    ⟨"Schedule",["U","spread"],["L","J","period","mid","block","A","V"],schedule⟩,
    ⟨"Angles",["U","period"],["O"],angles⟩,
    ⟨"Extend",["U","L"],["L","R"],extend⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready (S κ : ℕ) (hs : 0 < S) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) ∧
    Sweep.L S κ ≤ span (Sweep.arena S κ) :=
  ⟨Bounds.of_dims hs rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le⟩

def expanded (K R : Size) :=
  let ar := K+(K+K+K)
  let digit := (K+1+(0+1*0))+(K+K)
  let words := digit+(ar+(ar+(ar+(ar+(ar+ar)))))
  let body := ar+(K+K+K+K)+(1+2*K+2*K)
  let fill := K+(ar+(2*R+1)*body)
  words+(fill+fill)

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ = 37*K+1 + 2*(2*R+1)*(12*K+1) := by
  rw [work_expanded]
  have he (K R : Size) : (expanded K R).evalK κ =
      37*K.evalK κ+1 + 2*(2*R.evalK κ+1)*(12*K.evalK κ+1) := by
    simp only [expanded,Size.evalK,Size.eval]
    ring
  rw [he]; rfl

theorem work_order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨1,2⟩ := by
  let K := width S
  let R := Sweep.addrBits S
  let cost : Size := 37*K+1 + 2*(2*R+1)*(12*K+1)
  have eq : (node.work (program S)).evalK = cost.evalK := funext (exact_work S)
  rw [eq]
  unfold cost R K Sweep.addrBits Sweep.bound width
  generalize addr S = m
  cases m <;> apply Size.order_sound <;> rfl

/-- Each physical bit has nine unit-stride references. -/
def levelCost (K R : Size) :=
  let ar := K+(K+K+K)
  let steps := 1+2*K+2*K+2*K+2*K+2*K+2*K+2*K+2*K+2*K
  ar+R*((K+K+K+K+(ar+ar))+steps)

def angleCost (K R : Size) :=
  let ar := K+(K+K+K)
  K+(ar+(2*R+1)*(ar+(K+K+K+K)+(1+2*K+2*K)))

theorem schedule_expanded (S : ℕ) : schedule.work (program S) =
    expanded (width S) (Sweep.addrBits S) + levelCost (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem angles_expanded (S : ℕ) : angles.work (program S) =
    angleCost (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem schedule_work (S κ : ℕ) :
    let K := (dims S κ).K
    let R := Sweep.R S κ
    (schedule.work (program S)).evalK κ =
      (node.work (program S)).evalK κ + (4*K+R*(30*K+1)) := by
  have he (K R : Size) : (levelCost K R).evalK κ =
      4*K.evalK κ+R.evalK κ*(30*K.evalK κ+1) := by
    simp only [levelCost,Size.evalK,Size.eval]
    ring
  rw [schedule_expanded,work_expanded]
  exact congrArg (fun x => (expanded (width S) (Sweep.addrBits S)).evalK κ + x)
    (he (width S) (Sweep.addrBits S))

theorem angles_work (S κ : ℕ) :
    let K := (dims S κ).K
    let R := Sweep.R S κ
    (angles.work (program S)).evalK κ = 5*K+(2*R+1)*(12*K+1) := by
  have he (K R : Size) : (angleCost K R).evalK κ =
      5*K.evalK κ+(2*R.evalK κ+1)*(12*K.evalK κ+1) := by
    simp only [angleCost,Size.evalK,Size.eval]
    ring
  rw [angles_expanded,he]; rfl

def extendCost (K F : Size) :=
  let ar := K+(K+K+K)
  F*(K+(1+2*K)) + (F*(ar+(1+2*K+2*K+2*K)) + F*K)

theorem extend_expanded (S : ℕ) : extend.work (program S) =
    extendCost (width S) (Sweep.total S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem extend_work (S κ : ℕ) :
    (extend.work (program S)).evalK κ = Sweep.L S κ*(14*(dims S κ).K+2) := by
  have he (K F : Size) : (extendCost K F).evalK κ = F.evalK κ*(14*K.evalK κ+2) := by
    simp only [extendCost,Size.evalK,Size.eval]
    ring
  rw [extend_expanded,he]; rfl

/-- All ten scratch banks, even when combining the optional controls. -/
theorem scratch_exact (S κ : ℕ) :
    let g := program S
    ((g.buffers.drop 2).map fun b =>
      b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum =
        30 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+(a+(a+(a+(a+0))))))))) = _
  unfold a
  ring

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.AdaptiveMarks
