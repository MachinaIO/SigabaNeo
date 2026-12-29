import PE.ExpLUT.PostRanges

/-!
# Frequency negation with word-valued row and column widths

Scan physical bits from low to high. The carry in Dg controls the current
switch. After the switch, extend the OR with the current address digit
only if the next switch is in the row field. Otherwise clear it. In
particular, the first row bit seeds the carry without moving any data.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordNegate
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds)
open RotatePlanes (Plane)
open CoeffFFT (tab_at)
open FlatPass (negations exec lower)

variable {D : Dims} {κ r R v w n d i : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x y : Mem D} {c : Plane} {g : FlatTree.Shape}

def counters := ["L","R","tmp"]

def scratch := ["X","Dg","H","V","wrap"]
def changes := counters ++ "B" :: scratch

theorem local_changes : ∀ j ∈ changes, j ∈ localNames := by
  simp [changes,counters,scratch,localNames]

private def active (w n d : ℕ) := w < d ∧ d < w+n

private structure Clock (s : Bank D) (w n d : ℕ) : Prop where
  left : s "L" 0 = (w : ZMod D.q) - d
  right : s "R" 0 = (↑(w+n-1 : ℕ) : ZMod D.q) - d
  flag : s "tmp" 0 = 0 ↔ ¬ active w n d

private theorem tick_run (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hn : 0 < n) (fit : w+n ≤ R) (hd : d < R) (q : Clock s w n d) :
    ∃ t, Runs D κ p e tick s t ∧ Preserves s t counters ∧ Clock t w n (d+1) := by
  have eq (k : ℕ) (hk : k ≤ R) : (k : ZMod D.q) - d = 0 ↔ k = d := by
    rw [sub_eq_zero]
    refine ⟨fun h => ?_,fun h => congrArg _ h⟩
    have lt := (Nat.lt_two_pow_self (n := R)).trans b.space
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hk.trans_lt lt),
      Nat.mod_eq_of_lt (hd.trans lt)] at this
  have el : s "L" 0 = 0 ↔ w = d := by rw [q.left,eq _ (by omega)]
  have er : s "R" 0 = 0 ↔ w+n-1 = d := by rw [q.right,eq _ (by omega)]
  have fl : FitsRef D κ p e (ptr "L") := local_fits (by decide)
  have fr : FitsRef D κ p e (ptr "R") := local_fits (by decide)
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  let a := put s "tmp" 0 (if s "L" 0 = 0 then s "U" 0 else s "tmp" 0)
  let u := put a "tmp" 0 (if a "R" 0 = 0 then a "R" 0 else a "tmp" 0)
  let m := put u "L" 0 (u "L" 0 - u "U" 0)
  let t := put m "R" 0 (m "R" 0 - m "U" 0)
  have ra : Runs D κ p e (.select (ptr "tmp") (ptr "L") (ptr "tmp") (ptr "U")) s a :=
    .sel ft fl ft fu
  have ru : Runs D κ p e (.select (ptr "tmp") (ptr "R") (ptr "tmp") (ptr "R")) a u :=
    .sel ft fr ft fr
  have rm : Runs D κ p e (sub (ptr "L") (ptr "L") (ptr "U")) u m := .sub b.k fl fl fu
  have rt : Runs D κ p e (sub (ptr "R") (ptr "R") (ptr "U")) m t := .sub b.k fr fr fu
  refine ⟨t,.cons ra (.cons ru (.cons rm (.cons rt .nil))),?_,?_,?_,?_⟩
  · intro j hj
    simp [counters] at hj
    simp [t,m,u,a,put,hj]
  · simp [t,m,u,a,put,q.left,hu,sub_sub]
  · simp [t,m,u,a,put,q.right,hu,sub_sub]
  · have un : s "U" 0 ≠ 0 := by rw [hu,Ne,← ZMod.val_eq_zero,ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt D.one_lt_q]; decide
    simp [t,m,u,a,put,el,er]
    have hf := q.flag
    unfold active at *
    split
    · rename_i h
      exact iff_of_true (er.mpr h) (by omega)
    · split
      · exact iff_of_false un (by omega)
      · rw [hf]; omega

/-- At physical bit d, exactly this many logical negations have run. -/
private def done (w n d : ℕ) := min (n-1) (d-(w+1))

private def state (F w n d : ℕ) (c : Plane) (x y : Mem D) :=
  exec (negations F w (done w n d)) ((c,x),y)

private def gate (F w n d : ℕ) (c : Plane) (x y : Mem D) : Plane :=
  if w < d ∧ d < w+n then lower F w (done w n d) (state F w n d c x y).1.1
  else fun _ => false

private theorem data_step {F : ℕ} (hi : i < F) :
    FlatPass.switch F d (gate F w n d c x y) (state F w n d c x y).1.2 i =
      (state F w n (d+1) c x y).1.2 i := by
  unfold gate state
  split
  · have count : done w n (d+1) = done w n d + 1 := by unfold done; omega
    have bit : done w n d + 1 + w = d := by unfold done; omega
    rw [count,FlatPass.negations_succ,FlatPass.negate,bit]
  · have count : done w n (d+1) = done w n d := by unfold done; omega
    simp [count,FlatPass.switch,tab_at _ _ hi,RotatePlanes.scan]

private theorem gate_step {F : ℕ} (hi : i < F) (ha : active w n (d+1)) :
    gate F w n (d+1) c x y i = (gate F w n d c x y i || i.testBit d) := by
  unfold active at ha
  unfold gate state
  rw [ite_eq_left ha]
  by_cases h : w = d
  · subst d
    simp [done,lower,RotatePlanes.save,tab_at _ _ hi,RotatePlanes.bit]
  · have count : done w n (d+1) = done w n d + 1 := by unfold done; omega
    have bit : done w n d + 1 + w = d := by unfold done; omega
    rw [ite_eq_left (show w < d ∧ d < w+n by omega),count,FlatPass.negations_succ]
    simp only [FlatPass.negate,lower,Nat.succ_ne_zero,ite_false,RotatePlanes.save,
      tab_at _ _ hi,RotatePlanes.bit,bit]

private def Addresses (s : Bank D) (F : ℕ) := ∀ i < F, s "B" i = i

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

private def extend (w n d : ℕ) (c : Plane) : Plane :=
  if w < d+1 ∧ d+1 < w+n then fun j => c j || j.testBit d else fun _ => false

private theorem lane_run (room : Sweep.Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (hd : d < R) (hw : ("negBit" : Size).eval κ (bindVar e "c" i) = d) (hi : i < 2^R)
    (q : Clock s w n (d+1)) (small : 2^R < D.q) (cur : s "B" i = i)
    (snap : Has (s "wrap") (2^d) (2^R) x) (old : s "X" i = x i)
    (mask : s "Dg" i = BitPlanes.mask D c i) :
    ∃ t, Runs D κ p (bindVar e "c" i) lane s t ∧
      Preserves s t ["H","V","X","Dg"] ∧
      t "X" = Function.update (s "X") i (FlatPass.switch (2^R) d c x i) ∧
      t "Dg" = Function.update (s "Dg") i (BitPlanes.mask D (extend w n d c) i) := by
  let env := bindVar e "c" i
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
    simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (room.fits hb)
  have pos : ahead.idx.eval κ env = 2^d + 2^d + i := by
    change (2^("negBit" : Size).eval κ env + 2^("negBit" : Size).eval κ env) + (1 * env "c" + 0) = _
    rw [show ("negBit" : Size).eval κ env = d from hw]
    simp [env,bindVar]
  have fa : FitsRef D κ p env ahead := by
    unfold FitsRef
    rw [pos]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    exact ⟨show 2^d + 2^d + i + 1 ≤ 3 * span p by omega,by decide⟩
  have fb := fit "B" (by decide)
  have fh : FitsRef D κ p env (ptr "H") := local_fits (by decide)
  have ft : FitsRef D κ p env (ptr "V") := local_fits (by decide)
  have fx := fit "X" (by decide)
  have fg := fit "Dg" (by decide)
  have hk := (room.bind "c" i).k
  let dir := BitPlanes.plane D d i
  let a := put s "H" 0 dir
  let b := put a "V" 0 (x (i ^^^ 2^d))
  let u := put b "X" i (FlatPass.switch (2^R) d c x i)
  let m := put u "V" 0 (BitPlanes.mask D (fun j => c j || j.testBit d) i)
  let v := put m "Dg" i (BitPlanes.mask D (extend w n d c) i)
  have digit := Runs.bit (s := s) (i := "negBit") hk fh fb
  have address : Stripes.get s κ (bindVar e "c" i) (cell "B") = i := by
    simp [Stripes.get,cell,Index.eval,Size.eval,bindVar,cur]
  rw [hw,address,BitPlanes.digit (hi.trans small)] at digit
  have pick : Runs D κ p env (.select (ptr "V") (ptr "H") (cell "wrap") ahead) a b := by
    have run := Runs.sel (s := a) ft fh (fit "wrap" (by decide)) fa
    have h : Stripes.get a κ env ahead = s "wrap" (2^d + 2^d + i) := by
      rw [Stripes.get,pos]; rfl
    rw [h] at run
    have g : Stripes.get a κ env (cell "wrap") = s "wrap" i := by
      simp [Stripes.get,cell,Index.eval,Size.eval,env,bindVar,a,put]
    rw [g,show Stripes.get a κ env (ptr "H") = dir by simp [a,put,Stripes.get,ptr,Index.eval],
      neighbor hd hi snap] at run
    exact run
  have move : Runs D κ p env (.select (cell "X") (cell "Dg") (ptr "V") (cell "X")) b u := by
    have run := Runs.sel (s := b) fx fg ft fx
    cases h : c i <;>
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,u,b,a,put,
        old,mask,FlatPass.switch,tab_at _ _ hi,RotatePlanes.scan,BitPlanes.mask,h,one_ne D] using run
  have carry : Runs D κ p env (.select (ptr "V") (ptr "H") (ptr "H") (cell "Dg")) u m := by
    have run := Runs.sel (s := u) ft fh fh fg
    cases h : i.testBit d <;>
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,m,u,b,a,dir,put,
        mask,BitPlanes.plane,BitPlanes.mask,h,one_ne D] using run
  have fire : FitsRef D κ p env (ptr "tmp") := local_fits (by decide)
  have save : Runs D κ p env (.select (cell "Dg") (ptr "tmp") (ptr "V") (ptr "tmp")) m v := by
    have run := Runs.sel (s := m) fg fire ft fire
    by_cases ha : active w n (d+1)
    · have nz := mt q.flag.mp (not_not.mpr ha)
      unfold active at ha
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,v,m,u,b,a,put,
        nz,extend,ha] using run
    · have z := q.flag.mpr ha
      have off : extend w n d c = fun _ => false := ite_eq_right ha
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,v,m,u,b,a,put,
        z,off,BitPlanes.mask] using run
  refine ⟨v,.cons digit (.cons pick (.cons move (.cons carry (.cons save .nil)))),?_,?_,?_⟩
  · intro j hj
    simp at hj
    simp [v,m,u,b,a,put,hj]
  all_goals simp [v,m,u,b,a,put]

private theorem sweep_run (room : Sweep.Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (hd : d < R) (hw : ("negBit" : Size).eval κ e = d)
    (q : Clock s w n (d+1)) (small : 2^R < D.q) (addr : Addresses s (2^R))
    (input : Has (s "X") 0 (2^R) x)
    (mask : Has (s "Dg") 0 (2^R) (BitPlanes.mask D c)) :
    ∃ t, Runs D κ p e sweep s t ∧ Preserves s t scratch ∧
      Addresses t (2^R) ∧
      Has (t "X") 0 (2^R) (FlatPass.switch (2^R) d c x) ∧
      Has (t "Dg") 0 (2^R) (BitPlanes.mask D (extend w n d c)) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have fx : FitsRef D κ p e (ptr "X") (2^R) := by
    exact ⟨show 0 + 2^R ≤ 3 * span p by omega,Nat.two_pow_pos _⟩
  have fw : FitsRef D κ p e (ptr "wrap" offset) (2^R) := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    refine ⟨?_,Nat.two_pow_pos _⟩
    change 2^("negBit" : Size).eval κ e + 0 + 2^R ≤ 3 * span p
    rw [hw]
    omega
  let b := writeRange s "wrap" (2^d) (2^R) (s "X")
  have cp : Runs D κ p e (.copy (ptr "wrap" offset) (ptr "X") "F") s b := by
    simpa [b,ptr,Index.eval,offset,Size.eval,show e "negBit" = d from hw] using
      Runs.copy (s := s) (sz := "F") room.f fw fx
  simp only [Has,zero_add] at input mask
  have snap : Has (b "wrap") (2^d) (2^R) x := by
    intro j hj
    simp [b,writeRange,hj,input j hj]
  let out := FlatPass.switch (2^R) d c x
  let gate := BitPlanes.mask D (extend w n d c)
  let I := fun (i : ℕ) (t : Bank D) =>
    Preserves b t ["H","V","X","Dg"] ∧
    (∀ j, t "X" j = if j < i then out j else s "X" j) ∧
    (∀ j, t "Dg" j = if j < i then gate j else s "Dg" j)
  have init : I 0 b := by
    refine ⟨fun _ _ => rfl,?_,?_⟩ <;> simp [b,writeRange]
  have run : ∃ t, Runs D κ p e (.loop "c" "F" lane) b t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) room.f init ?_
    rintro i hi t ⟨fr,hx,hg⟩
    have st : ("negBit" : Size).eval κ (bindVar e "c" i) = d := by
      simpa [Size.eval,bindVar] using hw
    have qt : Clock t w n (d+1) := by
      refine ⟨?_,?_,?_⟩
      · rw [fr _ (by decide)]; exact q.left
      · rw [fr _ (by decide)]; exact q.right
      · rw [fr _ (by decide)]; exact q.flag
    obtain ⟨u,ru,fu,xu,gu⟩ := lane_run room alloc hd st hi qt small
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
    simp [scratch] at hq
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

private theorem seed_loop (room : Sweep.Room D p e (2^R)) (hu : s "U" 0 = 1)
    (hz : s "tmp" 0 = 0) (hv : s "V" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" "F" seedLane) s t ∧ Preserves s t ["B","Dg","V"] ∧
      Addresses t (2^R) ∧ ∀ i < 2^R, t "Dg" i = 0 := by
  let I := fun (j : ℕ) (t : Bank D) =>
    Preserves s t ["B","Dg","V"] ∧ t "V" 0 = j ∧
    Addresses t j ∧ ∀ i < j, t "Dg" i = 0
  have init : I 0 s := ⟨fun _ _ => rfl,by simpa using hv,by intro i hi; omega,by intro i hi; omega⟩
  have run : ∃ t, Runs D κ p e (.loop "c" "F" seedLane) s t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) room.f init ?_
    rintro i hi t ⟨fr,hc,addr,mask⟩
    let env := bindVar e "c" i
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (room.fits hb)
    have ft : FitsRef D κ p env (ptr "V") := local_fits (by decide)
    have hk := (room.bind "c" i).k
    let u := put t "B" i (↑i)
    let a := put u "Dg" i 0
    have cp : Runs D κ p env (.copy (cell "B") (ptr "V") 1) t u := by
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,u,hc] using
        Runs.copy_one (s := t) (fit "B" (by decide)) ft
    have z : Runs D κ p env (.copy (cell "Dg") (ptr "tmp") 1) u a := by
      simpa [Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,env,bindVar,a,u,put,
        fr "tmp" (by decide),hz] using Runs.copy_one (s := u) (fit "Dg" (by decide))
          (local_fits (b := "tmp") (by decide))
    have inc : Runs D κ p env (add (ptr "V") (ptr "V") (ptr "U")) a
        (put a "V" 0 (↑(i+1 : ℕ))) := by
      simpa [Stripes.set,Stripes.get,ptr,Index.eval,a,u,put,hc,fr "U" (by decide),hu] using
        Runs.add (s := a) hk ft ft (local_fits (b := "U") (by decide))
    refine ⟨_,.cons cp (.cons z (.cons inc .nil)),?_,by simp [put],?_,?_⟩
    · intro j hj
      have h := fr j hj
      simp at hj
      simp [a,u,put,hj,h]
    · intro j hj
      by_cases he : j = i
      · subst j; simp [a,u,put]
      · simp [a,u,put,he,addr j (by omega)]
    · intro j hj
      by_cases he : j = i
      · subst j; simp [a,u,put]
      · simp [a,u,put,he,mask j (by omega)]
  obtain ⟨t,rt,fr,_,addr,mask⟩ := run
  exact ⟨t,rt,fr,addr,mask⟩

private theorem seed_run (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑w) (hrow : s "period" 0 = ↑n) (hn : 0 < n) :
    ∃ t, Runs D κ p e seed s t ∧ Preserves s t ["L","R","tmp","B","Dg","V"] ∧
      Clock t w n 0 ∧ Addresses t (2^R) ∧ ∀ i < 2^R, t "Dg" i = 0 := by
  have f (j : String) (hj : j ∈ localNames) : FitsRef D κ p e (ptr j) := local_fits hj
  have fr := f "R" (by decide)
  have ft := f "tmp" (by decide)
  have fu := f "U" (by decide)
  have fm := f "mid" (by decide)
  let a := put s "L" 0 (s "mid" 0)
  let u := put a "R" 0 (a "mid" 0 + a "period" 0)
  let m := put u "R" 0 (u "R" 0 - u "U" 0)
  let l := put m "tmp" 0 (m "U" 0 - m "U" 0)
  let z := put l "V" 0 (l "tmp" 0)
  have ra : Runs D κ p e (.copy (ptr "L") (ptr "mid") 1) s a :=
    Runs.copy_one (f "L" (by decide)) fm
  have ru : Runs D κ p e (add (ptr "R") (ptr "mid") (ptr "period")) a u :=
    .add b.k fr fm (f "period" (by decide))
  have rm : Runs D κ p e (sub (ptr "R") (ptr "R") (ptr "U")) u m := .sub b.k fr fr fu
  have rl : Runs D κ p e (sub (ptr "tmp") (ptr "U") (ptr "U")) m l := .sub b.k ft fu fu
  have rz : Runs D κ p e (.copy (ptr "V") (ptr "tmp") 1) l z :=
    Runs.copy_one (f "V" (by decide)) ft
  obtain ⟨t,rt,ff,ids,zero⟩ := seed_loop (κ := κ) (s := z) b.toRoom hu
    (by simp [z,l,put]) (by simp [z,l,put])
  refine ⟨t,.cons ra (.cons ru (.cons rm (.cons rl (.cons rz (.cons rt .nil))))),
    ?_,⟨?_,?_,?_⟩,ids,zero⟩
  · intro j hj
    simp at hj
    rw [ff _ (by simp [hj])]
    simp [z,l,m,u,a,put,hj]
  · rw [ff _ (by decide)]
    simp [z,l,m,u,a,put,hcol]
  · rw [ff _ (by decide),Nat.cast_sub (show 1 ≤ w+n by omega)]
    simp [z,l,m,u,a,put,hu,hcol,hrow]
  · rw [ff _ (by decide)]
    simp [z,l,put,active]

private structure Progress (s t : Bank D) (R w n d : ℕ) (c : Plane) (x y : Mem D) : Prop where
  frame : Preserves s t changes
  clock : Clock t w n d
  addr : Addresses t (2^R)
  data : Has (t "X") 0 (2^R) (state (2^R) w n d c x y).1.2
  mask : Has (t "Dg") 0 (2^R) (BitPlanes.mask D (gate (2^R) w n d c x y))
  tail : ∀ i, 2^R ≤ i → t "X" i = s "X" i

private theorem step_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hn : 0 < n) (fit : w+n ≤ R) (hd : d < R)
    (prev : Progress s t R w n d c x y) :
    ∃ a, Runs D κ p (bindVar e "negBit" d) (.seq [tick,sweep]) t a ∧
      Progress s a R w n (d+1) c x y := by
  have h := b.bind "negBit" d
  obtain ⟨u,ru,fu,qu⟩ := tick_run (κ := κ) h
    (by rw [prev.frame _ (by decide),hu]) hn fit hd prev.clock
  have addr : Addresses u (2^R) := by
    unfold Addresses
    rw [fu _ (by decide)]
    exact prev.addr
  obtain ⟨a,ra,fa,ids,out,mask,tail⟩ := sweep_run (κ := κ) h.toRoom alloc hd
    (by simp [Size.eval,bindVar]) qu b.space addr
    (x := (state (2^R) w n d c x y).1.2) (by rw [fu _ (by decide)]; exact prev.data)
    (c := gate (2^R) w n d c x y) (by rw [fu _ (by decide)]; exact prev.mask)
  refine ⟨a,.cons ru (.cons ra .nil),prev.frame.again
    ((fu.chain fa).more (by simp [changes,counters,scratch])),⟨?_,?_,?_⟩,ids,?_,?_,?_⟩
  · rw [fa _ (by decide)]; exact qu.left
  · rw [fa _ (by decide)]; exact qu.right
  · rw [fa _ (by decide)]; exact qu.flag
  · intro j hj
    rw [out j hj,data_step hj]
  · intro j hj
    rw [mask j hj,BitPlanes.mask,BitPlanes.mask]
    by_cases ha : w < d+1 ∧ d+1 < w+n
    · rw [extend,ite_eq_left ha,gate_step hj ha]
    · simp only [extend,gate,ite_eq_right ha]
  · intro j hj
    rw [tail j hj,fu _ (by decide),prev.tail j hj]

/-- A word-selected interval of positive length, including the case
where the field ends exactly at the arena boundary. -/
theorem interval_run (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (hcol : s "mid" 0 = ↑w) (hrow : s "period" 0 = ↑n)
    (hn : 0 < n) (fit : w+n ≤ R) (hx : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (exec (negations (2^R) w (n-1)) ((c,x),y)).1.2 ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  obtain ⟨u,ru,fu,q,ids,z⟩ := seed_run (κ := κ) b hu hcol hrow hn
  have init : Progress s u R w n 0 c x y := by
    refine ⟨fu.more (by simp [changes,counters,scratch]),q,ids,?_,?_,?_⟩
    · rw [fu _ (by decide)]
      simpa [state,done,negations,exec] using hx
    · intro i hi
      simp [z i hi,BitPlanes.mask,gate]
    · intro j _
      rw [fu _ (by decide)]
  have loop : ∃ t, Runs D κ p e (.loop "negBit" "lgF" (.seq [tick,sweep])) u t ∧
      Progress s t R w n R c x y := by
    refine Runs.loop_inv (I := fun d t => Progress s t R w n d c x y) b.address init ?_
    intro d hd a ha
    exact step_run b alloc hu hn fit hd ha
  obtain ⟨t,rt,endState⟩ := loop
  refine ⟨t,.cons ru (.cons rt .nil),endState.frame,?_,endState.tail⟩
  simpa only [state,show done w n R = n-1 by unfold done; omega] using endState.data

theorem runs_tail (_hg : 3 ≤ g.e) (hr : g.e+3 ≤ R) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (hcol : s "mid" 0 = ↑(FlatPass.cols g))
    (hrow : s "period" 0 = ↑(FlatPass.rows g)) (hx : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (PostRanges.negate R g c y x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i :=
  interval_run b alloc hu hcol hrow (Nat.succ_pos _)
    (by rw [add_comm,FlatPass.bits]; exact hr) hx c y

theorem runs (hg : 3 ≤ g.e) (hr : g.e+3 ≤ R) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (hcol : s "mid" 0 = ↑(FlatPass.cols g))
    (hrow : s "period" 0 = ↑(FlatPass.rows g)) (hx : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (PostRanges.negate R g c y x) := by
  obtain ⟨t,rt,ft,out,_⟩ := runs_tail (κ := κ) hg hr b alloc hu hcol hrow hx c y
  exact ⟨t,rt,ft,out⟩

/-- The existing store semantics applies without any further primitives. -/
theorem execute {S : ℕ} {m : Type → Type} [Monad m] [Alternative m]
    [LawfulMonad m] [LawfulFailure m] {H : Handler m}
    (buf : BuffersOK S) (coins : H.coins 0 = pure [])
    (hg : 3 ≤ g.e) (hr : g.e+3 ≤ R) (b : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (hcol : s "mid" 0 = ↑(FlatPass.cols g))
    (hrow : s "period" 0 = ↑(FlatPass.rows g)) (hx : Has (s "X") 0 (2^R) x)
    (c : Plane) (y : Mem D) :
    ∃ t, Realizes S κ H p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (PostRanges.negate R g c y x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  obtain ⟨t,rt,out⟩ := runs_tail (κ := κ) hg hr b alloc hu hcol hrow hx c y
  exact ⟨t,lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank) buf coins rt b.k rfl,out⟩

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Word-controlled frequency negation"
  sizes := [("K",width S),("F",Sweep.total S),("e",BitPlanes.Cost.exponent S),
    ("lgF",Sweep.addrBits S),("choices",Sweep.bound S)]
  buffers := ("U" :: "mid" :: "period" :: changes).map fun j => ⟨j,3*"F","K"⟩
  algorithms := [⟨"WordNegate",["X","U","mid","period"],["X"],node⟩]

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem standalone {S : ℕ} (hS : 0 < S) (hg : 3 ≤ g.e) (hr : g.e+3 ≤ Sweep.R S κ)
    {s : Bank (dims S κ)} {x : Mem (dims S κ)} (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑(FlatPass.cols g)) (hrow : s "period" 0 = ↑(FlatPass.rows g))
    (hx : Has (s "X") 0 (Sweep.L S κ) x) (c : Plane) (y : Mem (dims S κ)) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S).sizeEnv κ) node s t ∧
      Preserves s t changes ∧ Has (t "X") 0 (Sweep.L S κ)
        (PostRanges.negate (Sweep.R S κ) g c y x) := by
  have b : Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) :=
    Bounds.of_dims hS rfl rfl rfl rfl rfl
  exact runs hg hr b (Sweep.span_arena S κ).symm.le hu hcol hrow hx c y

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | j+1 => moves K j + 2*K

/-- Eight unit-stride references per lane. The copy destination and
the lookahead source both incur full nonlinear head movement. -/
def expanded (K F R : Size) : Size :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let digit := (K+1+(R+1*R))+(K+K)
  let init := K+(ar+(ar+(ar+(K+F*((K+(K+ar))+moves K 2)))))
  let clock := sel+(sel+(ar+ar))
  let body := digit+(sel+(sel+(sel+sel)))
  let pass := F*K+F*(body+moves K 8)
  let full := (3*F)*K
  init+R*((clock+pass)+(1+full+full))

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (width S) (Sweep.total S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

def cost (K F R : ℕ) :=
  14*K + F*(10*K+1) + R*(16*K+1+F*(42*K+2+2*R))

theorem exact_work (S κ : ℕ) :
    (node.work (program S)).evalK κ = cost (dims S κ).K (Sweep.L S κ) (Sweep.R S κ) := by
  rw [work_expanded]
  suffices ∀ K F R : Size, (expanded K F R).evalK κ =
      cost (K.evalK κ) (F.evalK κ) (R.evalK κ) from
    this (width S) (Sweep.total S) (Sweep.addrBits S)
  intro K F R
  simp only [expanded,moves,cost,Size.evalK,Size.eval]
  ring

theorem bounds (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    42*R*F*K ≤ (node.work (program S)).evalK κ ∧
      (node.work (program S)).evalK κ ≤ 44*R*F*K := by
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
  have step := Nat.mul_le_mul_left (R*F) (show 2*(2+2*R) ≤ K by omega)
  have rk := Nat.mul_le_mul_left R (show 1 ≤ K by omega)
  have fk := Nat.mul_le_mul_left F (show 1 ≤ K by omega)
  change 42*R*F*K ≤ cost K F R ∧ cost K F R ≤ 44*R*F*K
  unfold cost
  ring_nf at base extra start step rk fk ⊢
  omega

theorem reported_order (S : ℕ) : (node.work (program S)).order = some ⟨3,4⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem work_order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,4⟩ :=
  Size.order_sound (reported_order S)

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordNegate
