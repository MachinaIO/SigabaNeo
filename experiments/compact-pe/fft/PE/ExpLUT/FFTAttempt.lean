import PE.ExpLUT.FFTControl

/-!
# Executing one possible public split

A register holds the requested exponent. The two loops supply candidates
2*(z+2)+a, ordered by z and then a. Each candidate gets a private working
copy. Only the matching answer commits. Thus an inactive candidate sees
arbitrary canonical inputs without any promises about their coefficient
norm. All rounds, including misses, are charged by the implementation.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree

variable {D : Dims} {κ F r v R i j z a : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {inv side : Bool} {σ : Shape} {x : Mem D} {op : Node}

theorem channel_in (b : Bool) : channel b ∈ localNames := by cases b <;> decide

def degree (z a : ℕ) := 2 * (z+2) + a

structure Choice (e : Env) (v z a : ℕ) : Prop where
  index : e "split" = z
  parity : e "parity" = a
  ltz : z < v
  lta : a < 2

theorem Choice.value (h : Choice e v z a) (κ : ℕ) :
    candidateSize.eval κ e = degree z a := by simp [candidateSize,Size.eval,h.index,h.parity,degree]

theorem Choice.lt (h : Choice e v z a) (hp : Bounds D p e r R v) : degree z a < D.q := by
  have := h.ltz
  have := h.lta
  have := hp.spare
  have := Nat.lt_two_pow_self (n := R)
  have := hp.space
  unfold degree
  omega

def oldCount (inv : Bool) (σ : Shape) := if inv then σ.child.cells else σ.cells
def newCount (inv : Bool) (σ : Shape) := oldCount (!inv) σ

def changeLevel (D : Dims) (r : ℕ) (inv : Bool) (σ : Shape) (x : Mem D) :=
  if inv then up D (FlatTree.width r) σ x else down D (FlatTree.width r) σ x

structure Kept (s t : Bank D) : Prop where
  unit : t "U" 0 = s "U" 0
  stack : t "spread" = s "spread"
  lanes : ∀ b, t (channel b) = s (channel b)

theorem Kept.trans (h : Kept s t) (k : Kept t u) : Kept s u :=
  ⟨k.unit.trans h.unit,k.stack.trans h.stack,fun b => (k.lanes b).trans (h.lanes b)⟩

theorem Kept.temp (s : Bank D) (y : ZMod D.q) : Kept s (put s "tmp" 0 y) :=
  ⟨by simp [put],by simp [put],fun b => by cases b <;> simp [put,channel]⟩

structure Still (side : Bool) (s t : Bank D) : Prop where
  unit : t "U" 0 = s "U" 0
  stack : t "spread" = s "spread"
  other : t (channel (!side)) = s (channel (!side))

theorem Still.refl (s : Bank D) : Still side s s := ⟨rfl,rfl,rfl⟩
theorem Still.trans (h : Still side s t) (k : Still side t u) : Still side s u :=
  ⟨k.unit.trans h.unit,k.stack.trans h.stack,k.other.trans h.other⟩

/-- A count-zero instance of this interface witnesses a safe run on
inactive arguments. The payload is free to use every other local bank. -/
def LevelSpec (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (inv : Bool) (op : Node) : Prop :=
  ∀ {e : Env} {s : Bank D} {z a : ℕ} (σ : Shape) (x : Mem D),
    Bounds D p e r R v → Choice e v z a → σ.e = degree z a →
    σ.child.cells ≤ FlatTree.width r → s "U" 0 = 1 → Has (s "X") 0 (oldCount inv σ) x →
    ∃ t, Runs D κ p e op s t ∧ Kept s t ∧
      Has (t "X") 0 (newCount inv σ) (changeLevel D r inv σ x)

theorem stageCopy_run (h : Bounds D p e r R v) (s : Bank D) (side : Bool) :
    ∃ t, Runs D κ p e (stageCopy side) s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (s (channel side)) := by
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) (2^R) := by
    change 0 + 2^R ≤ cap D p b ∧ _
    rw [Nat.zero_add]
    exact ⟨h.toRoom.fits hb,Nat.two_pow_pos _⟩
  refine ⟨_,Runs.copy (sz := "F") h.f (fit "X" (by decide)) (fit _ (channel_in side)),?_,?_⟩
  · exact ⟨rfl,rfl,fun b => by cases b <;> rfl⟩
  · intro j hj
    simp [writeRange,ptr,Index.eval,hj]

theorem commit_run (h : Bounds D p e r R v) (s : Bank D) (side : Bool) :
    ∃ t, Runs D κ p e (commit side) s t ∧ Still side s t ∧
      ∀ j < 2^R, t (channel side) j =
        if s "tmp" 0 = 0 then s "X" j else s (channel side) j := by
  let z := channel side
  let w : Mem D := fun j => if s "tmp" 0 = 0 then s "X" j else s z j
  have base : writes s z 0 w = s := by simp [writes]
  have run : Runs D κ p e (commit side) (writes s z 0 w) (writes s z (2^R) w) := by
    refine Runs.loop (sz := "F") (v := fun j => writes s z j w) h.f ?_
    intro j hj
    let u := writes s z j w
    let env := bindVar e "c" j
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p env (cell b) := by
      simpa [FitsRef,env,cell,Index.eval,Size.eval,bindVar] using hj.trans_le (h.toRoom.fits hb)
    have ft : FitsRef D κ p env (ptr "tmp") := local_fits (by decide)
    have fz := fit z (channel_in side)
    have r0 := Runs.sel (s := u) fz ft fz (fit "X" (by decide))
    have ht : "tmp" ≠ z := by cases side <;> decide
    rw [← writes_succ]
    simpa only [commitCell,env,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,
      bindVar,ite_true,Nat.zero_add,Nat.one_mul,Nat.add_zero,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,beq_self_eq_true,decide_true,u,writes_current,
      writes_other _ ht,w,z] using r0
  rw [base] at run
  refine ⟨_,run,?_,fun j hj => writes_before w hj⟩
  have hn : channel (!side) ≠ z := by cases side <;> decide
  exact ⟨congrFun (writes_other w (show "U" ≠ z by cases side <;> decide)) 0,
    writes_other _ (by cases side <;> decide),writes_other _ hn⟩

def Saved (side : Bool) (s : Bank D) (n : ℕ) (x : Mem D) :=
  Has (s (channel side)) 0 n x

theorem attempt_run (pays : LevelSpec D κ p r R v inv op)
    (h : Bounds D p e r R v) (hc : Choice e v z a) (hu : s "U" 0 = 1)
    (hk : s "spread" 0 = (↑i : ZMod D.q)) (hi : i < D.q)
    (hs : σ.e = degree z a) (hw : σ.child.cells ≤ FlatTree.width r)
    (hx : Saved side s (oldCount inv σ) x) :
    ∃ t, Runs D κ p e (attempt side op) s t ∧ Still side s t ∧
      (i = degree z a → Saved side t (newCount inv σ) (changeLevel D r inv σ x)) ∧
      (i ≠ degree z a → ∀ j < 2^R, t (channel side) j = s (channel side) j) := by
  have hL : oldCount inv σ ≤ 2^R := by
    rw [Shape.twice] at hw
    have := h.active
    unfold oldCount
    rw [Shape.twice]
    split <;> omega
  obtain ⟨u,ru,fu,gu⟩ := stageCopy_run (κ := κ) h s side
  have x0 : Has (u "X") 0 (oldCount inv σ) x := by
    intro j hj
    rw [gu j (hj.trans_le hL)]
    simpa using hx j hj
  obtain ⟨w,rw',fw,gw⟩ := pays σ x h hc hs hw (fu.unit.trans hu) x0
  have k := fu.trans fw
  have first := constant_run (κ := κ) (p := p) (buf := "tmp") h.k (k.unit.trans hu)
    (by decide) (by decide) (hc.value κ)
  let w₁ := put w "tmp" 0 (↑(degree z a))
  let d := (↑(degree z a) : ZMod D.q) - i
  let w₂ := put w₁ "tmp" 0 d
  have t0 : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have diff : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "spread")) w₁ w₂ := by
    convert Runs.sub (s := w₁) h.k t0 t0 (local_fits (b := "spread") (by decide)) using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,w₂,w₁,put,k.stack,hk,d]
  have fk := (k.trans (Kept.temp _ _)).trans (Kept.temp w₁ d)
  have hz : w₂ "tmp" 0 = 0 ↔ i = degree z a := by
    simp only [w₂,put,Function.update_self,d,sub_eq_zero]
    constructor
    · intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (hc.lt h)] at this
      exact this.symm
    · rintro rfl; rfl
  obtain ⟨t,rt,ft,gt⟩ := commit_run (κ := κ) h w₂ side
  refine ⟨t,.cons ru (.cons rw' (.cons first (.cons diff (.cons rt .nil)))),
    ⟨ft.unit.trans fk.unit,ft.stack.trans fk.stack,ft.other.trans (fk.lanes _)⟩,?_,?_⟩
  · intro he j hj
    have hL' : newCount inv σ ≤ 2^R := by
      rw [Shape.twice] at hw
      have := h.active
      unfold newCount oldCount
      rw [Shape.twice]
      split <;> omega
    rw [zero_add,gt j (hj.trans_le hL'),ite_eq_left (hz.mpr he)]
    simpa [w₂,w₁,put] using gw j hj
  · intro he j hj
    rw [gt j hj,ite_eq_right (mt hz.mp he)]
    exact congrFun (fk.lanes side) j

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
