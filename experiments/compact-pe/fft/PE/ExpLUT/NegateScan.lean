import PE.ExpLUT.FFTAttempt
import PE.ExpLUT.FlatPass
import PE.ExpLUT.BitPlanes

/-!
# Forward frequency negation on the physical bank

Dg holds the OR of the row bits below the next wire. Seed it from
the low row bit, then extend it until the final switch. Each round
takes one shifted snapshot of X. Two unit-stride streams in that snapshot
give the two possible directions of the switch. Both fit, and only the
chosen stream has to hold a copied word.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.NegateScan

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open RotatePlanes (Plane)
open CoeffFFT (tab_at)

variable {D : Dims} {κ r R v z a w d i : ℕ} {p : Plan} {e : Env}
  {s : Bank D} {x y : Mem D} {c : Plane}

def changes := ["X","Dg","B","H","tmp","wrap"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,localNames]

private def Addresses (s : Bank D) (F : ℕ) := ∀ i < F, s "B" i = i

private theorem seed_run (room : Sweep.Room D p e (2^R)) (hu : s "U" 0 = 1)
    (small : 2^R < D.q)
    (hw : ∀ j < 2^R, columns.eval κ (bindVar e "c" j) = w) :
    ∃ t, Runs D κ p e seed s t ∧ Preserves s t ["B","Dg","tmp"] ∧
      Addresses t (2^R) ∧ Has (t "Dg") 0 (2^R) (BitPlanes.plane D w) := by
  let I := fun (j : ℕ) (t : Bank D) =>
    Preserves s t ["B","Dg","tmp"] ∧ t "tmp" 0 = j ∧
    Addresses t j ∧ Has (t "Dg") 0 j (BitPlanes.plane D w)
  have f : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have reset := Runs.sub (s := s) room.k (local_fits (b := "tmp") (by decide)) f f
  rw [sub_self] at reset
  have init : I 0 (put s "tmp" 0 0) := by
    exact ⟨(put_frame _ _ _ _).more (by simp),by simp [put],by intro i hi; omega,by intro i hi; omega⟩
  have run : ∃ t, Runs D κ p e (.loop "c" "F" seedLane) (put s "tmp" 0 0) t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) room.f init ?_
    rintro i hi t ⟨fr,hc,addr,mask⟩
    let env := bindVar e "c" i
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (room.fits hb)
    have ft : FitsRef D κ p env (ptr "tmp") := local_fits (by decide)
    have hk := (room.bind "c" i).k
    let u := put t "B" i (↑i)
    let v := put u "Dg" i (BitPlanes.plane D w i)
    have cp : Runs D κ p env (.copy (cell "B") (ptr "tmp") 1) t u := by
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,u,hc] using
        Runs.copy_one (s := t) (fit "B" (by decide)) ft
    have digit := Runs.bit (s := u) (i := columns) hk (fit "Dg" (by decide)) ft
    rw [hw i hi,show Stripes.get u κ (bindVar e "c" i) (ptr "tmp") = i from hc,
      BitPlanes.digit (hi.trans small)] at digit
    have he : Stripes.set u κ (bindVar e "c" i) (cell "Dg") (BitPlanes.plane D w i) = v := by
      simp [v,Stripes.set,cell,Index.eval,Size.eval,bindVar]
    rw [he] at digit
    have inc : Runs D κ p env (add (ptr "tmp") (ptr "tmp") (ptr "U")) v
        (put v "tmp" 0 (↑(i+1 : ℕ))) := by
      simpa [Stripes.set,Stripes.get,ptr,Index.eval,v,u,put,hc,fr "U" (by decide),hu] using
        Runs.add (s := v) hk ft ft (local_fits (b := "U") (by decide))
    refine ⟨_,.cons cp (.cons digit (.cons inc .nil)),?_,by simp [put],?_,?_⟩
    · intro q hq
      have h := fr q hq
      simp at hq
      simp [v,u,put,hq,h]
    · intro j hj
      by_cases he : j = i
      · subst j; simp [v,u,put]
      · simp [v,u,put,he,addr j (by omega)]
    · intro j hj
      by_cases he : j = i
      · subst j; simp [v,u,put]
      · simpa [v,u,put,he] using mask j (by omega)
  obtain ⟨t,rt,fr,_,addr,mask⟩ := run
  exact ⟨t,.cons reset (.cons rt .nil),fr,addr,mask⟩

private theorem one_ne (D : Dims) : (1 : ZMod D.q) ≠ 0 := by
  intro he
  have h := BitPlanes.canonical D (fun _ => true) 0
  simp [BitPlanes.mask, he] at h

private theorem neighbor (hd : d < R) (hi : i < 2^R)
    (snap : Has (s "wrap") (2^d) (2^R) x) :
    (if BitPlanes.plane D d i = 0 then s "wrap" (2^d + 2^d + i) else s "wrap" i) =
      x (i ^^^ 2^d) := by
  have h := snap _ (BitStage.flip_lt hd hi)
  cases hb : i.testBit d with
  | true =>
    rw [BitStage.flip_down hb] at h
    simpa [BitPlanes.plane,BitPlanes.mask,hb,one_ne D] using h
  | false =>
    rw [BitStage.flip_up hb, show 2^d + (i + 2^d) = 2^d + 2^d + i by omega] at h
    rw [BitStage.flip_up hb]
    simpa [BitPlanes.plane,BitPlanes.mask,hb] using h

private def extend (more : Bool) (c : Plane) (d : ℕ) : Plane :=
  if more then fun j => c j || j.testBit d else c

private theorem lane_run (more : Bool) (room : Sweep.Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (hd : d < R) (hw : (wire more).eval κ (bindVar e "c" i) = d) (hi : i < 2^R)
    (small : 2^R < D.q) (cur : s "B" i = i)
    (snap : Has (s "wrap") (2^d) (2^R) x) (old : s "X" i = x i)
    (mask : s "Dg" i = BitPlanes.mask D c i) :
    ∃ t, Runs D κ p (bindVar e "c" i) (lane more) s t ∧
      Preserves s t ["H","tmp","X","Dg"] ∧
      t "X" = Function.update (s "X") i (FlatPass.switch (2^R) d c x i) ∧
      t "Dg" = Function.update (s "Dg") i (BitPlanes.mask D (extend more c d) i) := by
  let env := bindVar e "c" i
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
    simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (room.fits hb)
  have pos : (ahead more).idx.eval κ env = 2^d + 2^d + i := by
    change (2^(wire more).eval κ env + 2^(wire more).eval κ env) + (1 * env "c" + 0) = _
    rw [show (wire more).eval κ env = d from hw]
    simp [env,bindVar]
  have fa : FitsRef D κ p env (ahead more) := by
    unfold FitsRef
    rw [pos]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    exact ⟨show 2^d + 2^d + i + 1 ≤ 3 * span p by omega,by decide⟩
  have fb := fit "B" (by decide)
  have fh : FitsRef D κ p env (ptr "H") := local_fits (by decide)
  have ft : FitsRef D κ p env (ptr "tmp") := local_fits (by decide)
  have fx := fit "X" (by decide)
  have fg := fit "Dg" (by decide)
  have hk := (room.bind "c" i).k
  let dir := BitPlanes.plane D d i
  let a := put s "H" 0 dir
  let b := put a "tmp" 0 (x (i ^^^ 2^d))
  let u := put b "X" i (FlatPass.switch (2^R) d c x i)
  let v := put u "Dg" i (BitPlanes.mask D (extend true c d) i)
  have digit := Runs.bit (s := s) (i := wire more) hk fh fb
  have address : Stripes.get s κ (bindVar e "c" i) (cell "B") = i := by
    simp [Stripes.get,cell,Index.eval,Size.eval,bindVar,cur]
  rw [hw,address,BitPlanes.digit (hi.trans small)] at digit
  have pick : Runs D κ p env (.select (ptr "tmp") (ptr "H") (cell "wrap") (ahead more)) a b := by
    have run := Runs.sel (s := a) ft fh (fit "wrap" (by decide)) fa
    have h : Stripes.get a κ env (ahead more) = s "wrap" (2^d + 2^d + i) := by
      rw [Stripes.get,pos]; rfl
    rw [h] at run
    have g : Stripes.get a κ env (cell "wrap") = s "wrap" i := by
      simp [Stripes.get,cell,Index.eval,Size.eval,env,bindVar,a,put]
    rw [g,show Stripes.get a κ env (ptr "H") = dir by simp [a,put,Stripes.get,ptr,Index.eval],
      neighbor hd hi snap] at run
    exact run
  have move : Runs D κ p env (.select (cell "X") (cell "Dg") (ptr "tmp") (cell "X")) b u := by
    have run := Runs.sel (s := b) fx fg ft fx
    cases h : c i <;>
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,u,b,a,put,
        old,mask,FlatPass.switch,tab_at _ _ hi,RotatePlanes.scan,BitPlanes.mask,h,one_ne D] using run
  have carry : Runs D κ p env (.select (cell "Dg") (ptr "H") (ptr "H") (cell "Dg")) u v := by
    have run := Runs.sel (s := u) fg fh fh fg
    cases h : i.testBit d <;>
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,v,u,b,a,dir,put,
        mask,extend,BitPlanes.plane,BitPlanes.mask,h,one_ne D] using run
  cases more
  · refine ⟨_,.cons digit (.cons pick (.cons move .nil)),?_,?_,?_⟩
    · intro q hq
      simp at hq
      simp [u,b,a,put,hq]
    · simp [u,b,a,put]
    · simp [u,b,a,put,extend,← mask]
  · refine ⟨_,.cons digit (.cons pick (.cons move (.cons carry .nil))),?_,?_,?_⟩
    · intro q hq
      simp at hq
      simp [v,u,b,a,put,hq]
    all_goals simp [v,u,b,a,put]

private theorem round_run (more : Bool) (room : Sweep.Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (hd : d < R) (hw : (wire more).eval κ e = d)
    (small : 2^R < D.q) (addr : Addresses s (2^R))
    (input : Has (s "X") 0 (2^R) x)
    (mask : Has (s "Dg") 0 (2^R) (BitPlanes.mask D c)) :
    ∃ t, Runs D κ p e (round more) s t ∧ Preserves s t changes ∧
      Addresses t (2^R) ∧
      Has (t "X") 0 (2^R) (FlatPass.switch (2^R) d c x) ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (extend more c d)) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have fx : FitsRef D κ p e (ptr "X") (2^R) := by
    exact ⟨show 0 + 2^R ≤ 3 * span p by omega,Nat.two_pow_pos _⟩
  have fw : FitsRef D κ p e (ptr "wrap" (offset more)) (2^R) := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    refine ⟨?_,Nat.two_pow_pos _⟩
    change 2^(wire more).eval κ e + 0 + 2^R ≤ 3 * span p
    rw [hw]
    omega
  let b := writeRange s "wrap" (2^d) (2^R) (s "X")
  have cp : Runs D κ p e (.copy (ptr "wrap" (offset more)) (ptr "X") "F") s b := by
    simpa [b,ptr,Index.eval,offset,Size.eval,hw] using
      Runs.copy (s := s) (sz := "F") room.f fw fx
  simp only [Has,zero_add] at input mask
  have snap : Has (b "wrap") (2^d) (2^R) x := by
    intro j hj
    simp [b,writeRange,hj,input j hj]
  let out := FlatPass.switch (2^R) d c x
  let gate := BitPlanes.mask D (extend more c d)
  let I := fun (i : ℕ) (t : Bank D) =>
    Preserves b t ["H","tmp","X","Dg"] ∧
    (∀ j, t "X" j = if j < i then out j else s "X" j) ∧
    (∀ j, t "Dg" j = if j < i then gate j else s "Dg" j)
  have init : I 0 b := by
    refine ⟨fun _ _ => rfl,?_,?_⟩ <;> simp [b,writeRange]
  have run : ∃ t, Runs D κ p e (.loop "c" "F" (lane more)) b t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) room.f init ?_
    rintro i hi t ⟨fr,hx,hg⟩
    have st : (wire more).eval κ (bindVar e "c" i) = d := by
      cases more <;> simpa [wire,columns,beta,Size.eval,bindVar] using hw
    obtain ⟨u,ru,fu,xu,gu⟩ := lane_run more room alloc hd st hi small
      (show t "B" i = i by rw [fr _ (by decide)]; exact addr i hi)
      (show Has (t "wrap") (2^d) (2^R) x by rw [fr _ (by decide)]; exact snap)
      (by simp [hx,input i hi]) (c := c) (by simp [hg,mask i hi])
    refine ⟨u,ru,fr.again fu,?_,?_⟩
    · intro j
      by_cases he : j = i
      · subst j; simp [xu,out]
      · simp [xu,he,hx,show j < i+1 ↔ j < i by omega]
    · intro j
      by_cases he : j = i
      · subst j; simp [gu,gate]
      · simp [gu,he,hg,show j < i+1 ↔ j < i by omega]
  obtain ⟨t,rt,fr,hx,hg⟩ := run
  refine ⟨t,.cons cp (.cons rt .nil),?_,?_,?_,?_,?_⟩
  · intro q hq
    simp [changes] at hq
    rw [fr q (by simp [hq])]
    simp [b,writeRange,hq]
  · unfold Addresses
    rw [fr _ (by decide)]
    exact addr
  · intro j hj
    rw [zero_add,hx,ite_eq_left hj]
  · intro j hj
    rw [zero_add,hg,ite_eq_left hj]
  · intro j hj
    rw [hx,ite_eq_right (not_lt.mpr hj)]

/-- The mask is ready for the next switch, including at round zero
when the mathematical incoming carry is arbitrary. -/
private def Progress (s t : Bank D) (F w : ℕ) (c : Plane) (x y : Mem D) (k : ℕ) : Prop :=
  let q := FlatPass.exec (FlatPass.negations F w k) ((c,x),y)
  Preserves s t changes ∧ Addresses t F ∧ Has (t "X") 0 F q.1.2 ∧
  Has (t "Dg") 0 F (BitPlanes.mask D (FlatPass.lower F w k q.1.1)) ∧
  ∀ i, F ≤ i → t "X" i = s "X" i

theorem runs_tail (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.negations (2^R) (z+2+a+2) (z+2)) ((c,x),y)).1.2 ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  let w := z+2+a+2
  have low : ∀ j < 2^R, columns.eval κ (bindVar e "c" j) = w := by
    intros
    simp [columns,beta,Size.eval,bindVar,hc.index,hc.parity,w]
  obtain ⟨b,rb,fb,addr,data⟩ := seed_run h.toRoom hu h.space low
  have init : Progress s b (2^R) w c x y 0 := by
    refine ⟨fb.more (by simp [changes]),addr,?_,?_,?_⟩
    · rw [fb _ (by decide)]
      exact input
    · intro i hi
      rw [data i hi]
      simp [FlatPass.lower,RotatePlanes.save,tab_at _ _ hi,BitPlanes.plane,
        BitPlanes.mask,RotatePlanes.bit]
    · intro i _
      rw [fb _ (by decide)]
  have top : z+2+w < R := by
    have := hc.ltz
    have := hc.lta
    have := h.spare
    unfold w
    omega
  have count : steps.eval κ e = z+1 := by simp [steps,Size.eval,hc.index]
  have loop : ∃ t, Runs D κ p e (.loop "negBit" steps (round true)) b t ∧
      Progress s t (2^R) w c x y (z+1) := by
    refine Runs.loop_inv (I := fun k t => Progress s t (2^R) w c x y k) count init ?_
    rintro k hk t ⟨fr,ids,hx,hg,tail⟩
    have hd : k+1+w < R := by omega
    have hw : (wire true).eval κ (bindVar e "negBit" k) = k+1+w := by
      simp [wire,columns,beta,Size.eval,bindVar,hc.index,hc.parity,w]
    obtain ⟨u,ru,fu,ids',out,gate,same⟩ := round_run true (h.toRoom.bind "negBit" k)
      alloc hd hw h.space ids hx hg
    refine ⟨u,ru,?_⟩
    unfold Progress
    rw [FlatPass.negations_succ]
    refine ⟨fr.again fu,ids',out,?_,fun i hi => (same i hi).trans (tail i hi)⟩
    intro i hi
    rw [gate i hi,BitPlanes.mask,BitPlanes.mask]
    simp only [extend,ite_true,FlatPass.lower,Nat.succ_ne_zero,ite_false,RotatePlanes.save,
      tab_at _ _ hi,RotatePlanes.bit,FlatPass.negate]
  obtain ⟨t,rt,fr,ids,hx,hg,tail⟩ := loop
  have hw : (wire false).eval κ e = z+2+w := by
    simp [wire,columns,beta,Size.eval,hc.index,hc.parity,w]
  obtain ⟨u,ru,fu,_,out,_,same⟩ := round_run false h.toRoom alloc top hw h.space ids hx hg
  refine ⟨u,.cons rb (.cons rt (.cons ru .nil)),fr.again fu,?_,
    fun i hi => (same i hi).trans (tail i hi)⟩
  rw [FlatPass.negations_succ]
  exact out

theorem runs (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.negations (2^R) (z+2+a+2) (z+2)) ((c,x),y)).1.2 := by
  obtain ⟨t,rt,fr,hx,_⟩ := runs_tail (κ := κ) h hc alloc hu input c y
  exact ⟨t,rt,fr,hx⟩

set_option linter.overlappingInstances false in
/-- Lower the run to the existing store semantics. -/
theorem execute {S : ℕ} {m : Type → Type} [Monad m] [Alternative m]
    [LawfulMonad m] [LawfulFailure m] {H : Handler m}
    (buf : BuffersOK S) (coins : H.coins 0 = pure [])
    (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Realizes S κ H p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.negations (2^R) (z+2+a+2) (z+2)) ((c,x),y)).1.2 ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  obtain ⟨t,rt,out⟩ := runs_tail (κ := κ) h hc alloc hu input c y
  exact ⟨t,lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank) buf coins rt h.k rfl,out⟩

private theorem shape_bits (g : FlatTree.Shape) (he : g.e = Sweep.degree z a) (ha : a < 2) :
    FlatPass.cols g = z+2+a+2 ∧ FlatPass.rows g = z+2+1 := by
  change CoeffFFT.nextExp g.e + 1 = _ ∧ g.e/2+1 = _
  unfold Sweep.degree at he
  unfold CoeffFFT.nextExp
  omega

/-- Compose directly after the common row rounds. The input here is
the schedule without the forward-only negations. -/
theorem finish_forward (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (g : FlatTree.Shape) (he : g.e = Sweep.degree z a)
    (input : Has (s "X") 0 (2^R) (FlatPass.applyPass D R c y g true x)) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatPass.applyPass D R c y g false x) := by
  obtain ⟨hw,hn⟩ := shape_bits g he hc.lta
  let q := FlatPass.exec (FlatPass.rounds (2^R) (z+2+a+2) (z+2+1) (z+2+1)) ((c,x),y)
  have hx : Has (s "X") 0 (2^R) q.1.2 := by
    simpa only [FlatPass.applyPass,FlatPass.schedule,hw,hn,ite_true,List.append_nil] using input
  simp only [FlatPass.applyPass,FlatPass.schedule,hw,hn,Bool.false_eq_true,
    ite_false,Nat.add_sub_cancel,FlatPass.exec_append]
  exact runs h hc alloc hu hx q.1.1 q.2

/-- Each parent reads row (-j) mod T at the original column. This
includes row zero and permits an empty grid. -/
theorem runs_grid (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (g : FlatTree.Shape) (he : g.e = Sweep.degree z a)
    (fit : 8*g.cells ≤ 2^R) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      (∀ i, 2^R ≤ i → t "X" i = s "X" i) ∧
      ∀ f, FlatTree.Grid.Holds D g (s "X") f →
        FlatTree.Grid.Holds D g (t "X") (fun b j => f b ((g.p.T-j)%g.p.T)) := by
  obtain ⟨hw,hn⟩ := shape_bits g he hc.lta
  let q : FlatPass.State (ZMod D.q) := ((fun _ => false,s "X"),s "Y")
  obtain ⟨t,rt,fr,out,tail⟩ := runs_tail (κ := κ) h hc alloc hu (x := s "X")
    (by intro i _; rw [zero_add]) q.1.1 q.2
  refine ⟨t,rt,fr,tail,?_⟩
  intro f hf b hb j hj i hi
  have room : FlatPass.Room g.p (2^R) (z+2+a+2) (z+2+1) b := by
    refine ⟨?_,?_,?_⟩
    · rw [← hw]
      exact FlatFFT.Linear.plan_width g.e
    · rw [← hn]
      exact g.p.T_eq
    · rw [mul_assoc]
      rw [← g.grid] at fit
      exact (Nat.mul_le_mul_right _ hb).trans fit
  have res := FlatPass.negations_ok room (s := q) (x := f b) (hf b hb) (z+2) le_rfl j hj i hi
  have hj' : j < 2^(z+2+1) := room.rows ▸ hj
  rw [FlatFFT.route_at _ (FlatFFT.negation_fits _) _ hj' hi,FlatFFT.negation_eq hj',
    ← room.rows] at res
  have eq := out _ (room.inside hj hi)
  rw [zero_add] at eq
  exact eq.trans res

/-! ## Static checks and work on the FFTShape arena -/

namespace Cost

def program (S z a : ℕ) : Implementation where
  name := "Forward frequency negation"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("e",BitPlanes.Cost.exponent S),("choices",Sweep.bound S),
    ("split",.const z),("parity",.const a)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Negate",["X","U"],["X"],node⟩]

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem valid (S z a : ℕ) : (program S z a).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hS : 0 < S) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    let env := (program S z a).sizeEnv κ
    Sweep.Bounds (dims S κ) (Sweep.arena S κ) env (ringExp S κ)
      (Sweep.R S κ) (Sweep.splits S κ) ∧
    Sweep.Choice env (Sweep.splits S κ) z a ∧
    2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) :=
  ⟨Sweep.Bounds.of_dims hS rfl rfl rfl rfl rfl,⟨rfl,rfl,hz,ha⟩,(Sweep.span_arena S κ).symm.le⟩

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | j+1 => moves K j + 2*K

/-- The inner scan has eight moving references, six in the final round.
Each looped round pays two full wrap charges for nonlinear offsets. -/
def expanded (F K k b w : Size) : Size :=
  let digit := fun d => (K+1+(d+1*d))+(K+K)
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let body := digit (k+1+w)+(sel+(sel+sel))
  let pass := F*K + F*(body + moves K 8)
  let full := (3*F)*K
  let start := ar + F*((K+(digit w+ar))+moves K 2)
  let last := F*K + F*((digit (b+w)+(sel+sel)) + moves K 6)
  start + (k*(pass + (1+full+full)) + last)

theorem work_expanded (S z a : ℕ) :
    node.work (program S z a) =
      expanded (Sweep.total S) (width S) (.add (.const z) 1) (.add (.const z) 2)
        (.add (.add (.add (.const z) 2) (.const a)) 2) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

/-- k counts the rounds followed by another switch. -/
def cost (F K k w : ℕ) :=
  4*K + F*(12*K+2+2*w) + k*(1+F*(38*K+2+2*(k+1+w))) + F*(24*K+2+2*(k+1+w))

private theorem expanded_eval (F K w : Size) (z : ℕ) (κ : ℕ) :
    (expanded F K (.add (.const z) 1) (.add (.const z) 2) w).evalK κ =
      cost (F.evalK κ) (K.evalK κ) (z+1) (w.evalK κ) := by
  simp only [expanded,moves,Size.evalK,Size.eval,cost]
  ring

theorem exact_work (S z a κ : ℕ) :
    (node.work (program S z a)).evalK κ =
      cost (Sweep.L S κ) (dims S κ).K (z+1) (z+2+a+2) := by
  rw [work_expanded,expanded_eval]
  rfl

/-- Movement attributable to this node when embedded under either
candidate loop. Four references to wrap depend on the loop variable.
The counter is shared if the caller has other nodes in the same body. -/
theorem enclosing_glue (S z a κ : ℕ) (name : String) (bound : Size)
    (hn : name = "split" ∨ name = "parity") :
    (roundGlue (program S z a) name bound node).evalK κ =
      1 + 12 * Sweep.L S κ * (dims S κ).K := by
  let full := (3 * Sweep.total S) * width S
  have eq : roundGlue (program S z a) name bound node =
      1 + full + full + full + full := by
    rcases hn with rfl | rfl <;> run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  rw [eq]
  let n := 3 * Sweep.L S κ * (dims S κ).K
  change 1+n+n+n+n = _
  unfold n
  ring

private theorem cost_bounds {F K b w : ℕ} (hf : 16 ≤ F) (hk : 4*R+6+1 < K)
    (hb : b+1+w ≤ R) :
    (36+38*b)*F*K ≤ cost F K b w ∧ cost F K b w ≤ (38+39*b)*F*K := by
  have h0 := Nat.mul_le_mul_right K hf
  have h1 := Nat.mul_le_mul_left F (show 2*(2+2*w) ≤ K by omega)
  have h2 := Nat.mul_le_mul_left F (show 2*(2+2*(b+1+w)) ≤ K by omega)
  have seed : 4*K+F*(12*K+2+2*w) ≤ 13*F*K := by
    ring_nf at h0 h1 ⊢
    omega
  have step : 1+F*(38*K+2+2*(b+1+w)) ≤ 39*F*K := by
    ring_nf at h0 h2 ⊢
    omega
  have last : F*(24*K+2+2*(b+1+w)) ≤ 25*F*K := by
    ring_nf at h2 ⊢
    omega
  constructor
  · unfold cost
    ring_nf
    omega
  · exact (Nat.add_le_add (Nat.add_le_add seed (Nat.mul_le_mul_left b step)) last).trans_eq (by ring)

theorem work_bounds (S κ : ℕ) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    let F := Sweep.L S κ
    let K := (dims S κ).K
    (36+38*(z+1))*F*K ≤ (node.work (program S z a)).evalK κ ∧
    (node.work (program S z a)).evalK κ ≤ (38+39*(z+1))*F*K := by
  rw [exact_work]
  have h := Sweep.candidate S κ hz ha
  apply cost_bounds _ (Sweep.signed_room S κ) (by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ Sweep.R S κ by omega)

/-- One uniform bound over every public split and parity. -/
def budget (S : ℕ) := (38+39*Sweep.bound S)*Sweep.total S*width S

theorem work_budget (S κ : ℕ) (hz : z < Sweep.splits S κ) (ha : a < 2) :
    (node.work (program S z a)).evalK κ ≤ (budget S).evalK κ :=
  (work_bounds S κ hz ha).2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 39 (show z+1 ≤ Sweep.splits S κ by omega)) 38)))

theorem budget_order (S : ℕ) : IsTheta (budget S).evalK ⟨3,4⟩ := by
  have hn : IsTheta (38+39*Sweep.bound S : Size).evalK ⟨0,1⟩ := by
    unfold Sweep.bound
    generalize addr S = n
    cases n <;> apply Size.order_sound <;> rfl
  exact (hn.mul (Sweep.memory_order S)).congr fun _ => (Nat.mul_assoc _ _ _).symm

/-- The largest legal split attains this order for either parity. -/
theorem largest_order (S : ℕ) (ha : a < 2) :
    IsTheta (fun κ => (node.work (program S (Sweep.splits S κ - 1) a)).evalK κ) ⟨3,4⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨upper,lower⟩ := h κ hκ
  have hs : 0 < Sweep.splits S κ := Nat.succ_pos _
  have hz : Sweep.splits S κ - 1 < Sweep.splits S κ := by omega
  constructor
  · exact (work_budget S κ hz ha).trans (upper.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply lower.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (work_bounds S κ hz ha).1)
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show
      38+39*Sweep.splits S κ ≤ 2*(36+38*(Sweep.splits S κ-1+1)) by omega))

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.NegateScan
