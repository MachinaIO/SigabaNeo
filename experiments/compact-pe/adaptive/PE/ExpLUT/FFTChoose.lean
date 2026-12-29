import PE.ExpLUT.FFTDriver

/-!
# Whole-bank dispatch

Use the public exponent at the top of the stack to select a placement.
Only the placement is enumerated. The butterfly circuit can be paid once.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree Sweep

variable {D : Dims} {κ r R v z a j i : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {side : Bool} {σ : Shape} {x : Mem D} {op : Node} {f : Shape → Mem D → Mem D}

def Maps (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (op : Node)
    (f : Shape → Mem D → Mem D) : Prop :=
  ∀ {e : Env} {s : Bank D} {z a : ℕ} (σ : Shape) (x : Mem D),
    Bounds D p e r R v → Choice e v z a → σ.e = degree z a →
    s "U" 0 = 1 → Has (s "X") 0 (2^R) x →
    ∃ t, Runs D κ p e op s t ∧ Kept s t ∧ Has (t "X") 0 (2^R) (f σ x)

def base (σ : Shape) (x : Mem D) (f : Shape → Mem D → Mem D) (i : ℕ) :=
  if 4 ≤ σ.e ∧ σ.e < 4+i then f σ x else x

theorem choose (pays : Maps D κ p r R v op f) (small : σ.e ≤ r)
    (h : Bounds D p e r R v) (hc : Choice e v z a)
    (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (prev : Saved side s (2^R) (base σ x f (2*z+a))) :
    ∃ t, Runs D κ p e (attempt side op) s t ∧ Still side s t ∧
      Saved side t (2^R) (base σ x f (2*z+a+1)) := by
  have hi := small.trans_lt h.level_small
  let q : Shape := if σ.e = degree z a then σ else ⟨degree z a,0,0⟩
  have hs : q.e = degree z a := by unfold q; split <;> simp_all only
  obtain ⟨u,ru,fu,gu⟩ := stageCopy_run (κ := κ) h s side
  have x0 : Has (u "X") 0 (2^R) (base σ x f (2*z+a)) := by
    intro j hj
    rw [gu j hj]
    simpa using prev j hj
  obtain ⟨w,rw',fw,gw⟩ := pays q _ h hc hs (fu.unit.trans hu) x0
  have k := fu.trans fw
  have first := constant_run (κ := κ) (p := p) (buf := "tmp") h.k (k.unit.trans hu)
    (by decide) (by decide) (hc.value κ)
  let w₁ := put w "tmp" 0 (↑(degree z a))
  let d := (↑(degree z a) : ZMod D.q) - σ.e
  let w₂ := put w₁ "tmp" 0 d
  have t0 : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have diff : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "spread")) w₁ w₂ := by
    convert Runs.sub (s := w₁) h.k t0 t0 (local_fits (b := "spread") (by decide)) using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,w₂,w₁,put,k.stack,hk,d]
  have fk := (k.trans (Kept.temp _ _)).trans (Kept.temp w₁ d)
  have hz : w₂ "tmp" 0 = 0 ↔ σ.e = degree z a := by
    simp only [w₂,put,Function.update_self,d,sub_eq_zero]
    constructor
    · intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (hc.lt h)] at this
      exact this.symm
    · intro eq; rw [eq]
  obtain ⟨t,rt,ft,gt⟩ := commit_run (κ := κ) h w₂ side
  refine ⟨t,.cons ru (.cons rw' (.cons first (.cons diff (.cons rt .nil)))),
    ⟨ft.unit.trans fk.unit,ft.stack.trans fk.stack,ft.other.trans (fk.lanes _)⟩,?_⟩
  intro j hj
  by_cases he : σ.e = degree z a
  · have pre : ¬(4 ≤ σ.e ∧ σ.e < 4+(2*z+a)) := by unfold degree at he; omega
    have post : 4 ≤ σ.e ∧ σ.e < 4+(2*z+a+1) := by unfold degree at he; omega
    rw [zero_add,gt j hj,ite_eq_left (hz.mpr he),base,ite_eq_left post]
    have eq : q = σ := ite_eq_left he
    rw [eq,base,ite_eq_right pre] at gw
    simpa [w₂,w₁,put] using gw j hj
  · have eq : (4 ≤ σ.e ∧ σ.e < 4+(2*z+a+1)) ↔ (4 ≤ σ.e ∧ σ.e < 4+(2*z+a)) := by
      unfold degree at he
      omega
    have lane : w₂ (channel side) = s (channel side) := fk.lanes side
    rw [zero_add,gt j hj,ite_eq_right (mt hz.mp he),lane]
    simpa only [base,eq,zero_add] using prev j hj

theorem choose_all (pays : Maps D κ p r R v op f)
    (small : σ.e ≤ r) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (hx : Saved side s (2^R) x) :
    ∃ t, Runs D κ p e (walk side op) s t ∧ Still side s t ∧
      Saved side t (2^R) (if 4 ≤ σ.e then f σ x else x) := by
  let I (j : ℕ) (t : Bank D) := Still side s t ∧ Saved side t (2^R) (base σ x f j)
  have init : I (2*0) s := by
    refine ⟨.refl s,?_⟩
    rw [base,ite_eq_right (by omega)]; exact hx
  have step : ∀ z < v, ∀ t, I (2*z) t →
      ∃ u, Runs D κ p (bindVar e "split" z) (.loop "parity" 2 (attempt side op)) t u ∧
        I (2*(z+1)) u := by
    intro z hz t ht
    rw [Nat.mul_succ]
    refine Runs.loop_inv (I := fun a => I (2*z+a)) (n := 2) rfl ht ?_
    rintro a ha w ⟨st,prev⟩
    have c : Choice (bindVar (bindVar e "split" z) "parity" a) v z a :=
      ⟨by simp [bindVar],by simp [bindVar],hz,ha⟩
    have b := (h.bind "split" z).bind "parity" a
    obtain ⟨g,rg,sg,hg⟩ := choose pays small b c (st.unit.trans hu)
      ((congrFun st.stack 0).trans hk) prev
    exact ⟨g,rg,st.trans sg,hg⟩
  obtain ⟨t,rt,st,prog⟩ := Runs.loop_inv (I := fun z => I (2*z)) (sz := "choices")
    h.choices init step
  have lim : σ.e < 4+2*v := by have := h.cover; omega
  refine ⟨t,rt,st,?_⟩
  simpa only [base,lim,and_true] using prog

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
