import PE.ExpLUT.Practical.PackedRing.Network

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev PolyM (m : ℕ) := Fin N → ZMod m
def Coeff (m : ℕ) (x : Row) (A : PolyM m) := ∀ j : Fin N, Rep m (x j) (A j)
def Slots (m : ℕ) (x : Row) (A : PolyM m) :=
  ∀ j : Fin N, Rep m (x j) (nttAt (psi m : ZMod m) A j)
def forward (m : ℕ) (x : Row) := ct m 15 0 0 x
def backward (m : ℕ) (x : Row) : Row := fun i =>
  mul32 m (gs m 15 0 0 x i) (inverse m N)
def words (A : PolyM m) : Row := fun i => if h : i < N then (A ⟨i,h⟩).val else 0

variable {x y : Row} {A B : PolyM m}

theorem words_rep (h : Valid m) (A : PolyM m) : Coeff m (words A) A := by
  intro j
  rw [words,dite_eq_left j.isLt]
  exact ofVal h _

theorem Coeff.fits (hx : Coeff m x A) : Fits m N x := fun i hi => (hx ⟨i,hi⟩).fit

theorem Slots.fits (hx : Slots m x A) : Fits m N x := fun i hi => (hx ⟨i,hi⟩).fit

theorem Coeff.forward (hx : Coeff m x A) (h : Valid m) : Slots m (PackedRing.forward m x) A := by
  intro j
  have he := ct_eval (d := 0) (g := 0) (k := 15) h rfl (by decide) hx.fits j.isLt
  refine ⟨he.fit,he.eq.trans ?_⟩
  rw [mul_zero,zero_add,evalAt,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hx i).eq]
  rfl

theorem coprimeN (h : Valid m) : N.Coprime m :=
  (coprime_pow_two (odd h) 15).symm

theorem Slots.backward (hy : Slots m y A) (h : Valid m) :
    Coeff m (PackedRing.backward m y) A := by
  have hx := words_rep h A
  have hh (i) (hi : i < N) : y i = forward m (words A) i :=
    (hy ⟨i,hi⟩).val.symm.trans (hx.forward h ⟨i,hi⟩).val
  intro j
  have hr := (gs_ct (k := 15) (d := 0) (g := 0) h hx.fits j.isLt hh).times
    (inverse_rep h (coprimeN h)) h
  rw [show (2:ZMod m)^15 = ↑N by norm_num [N],(hx j).eq,mul_right_comm,
    ZMod.coe_mul_inv_eq_one N (coprimeN h),one_mul] at hr
  exact hr

theorem all_coeff (_h : Valid m) (hx : Fits m N x) :
    Coeff m x (fun j => (x j:ZMod m)) := fun j => ⟨hx _ j.isLt,rfl⟩

theorem roundtrip (h : Valid m) (hx : Fits m N x) (hi : i < N) :
    backward m (forward m x) i = x i := by
  have e := all_coeff h hx
  exact (((e.forward h).backward h ⟨i,hi⟩).val.symm.trans (e ⟨i,hi⟩).val)

def slotPoly (A : PolyM m) : PolyM m := fun i => nttAt (psi m:ZMod m) A i

theorem all_slots (h : Valid m) (hy : Fits m N y) : ∃ A, Slots m y A := by
  let : NeZero m := ⟨(pos h).ne'⟩
  have he (B : PolyM m) : Slots m (words (slotPoly B)) B := words_rep h _
  have hinj : Function.Injective (slotPoly (m := m)) := by
    intro a b hab
    have ha := (he a).backward h
    rw [hab] at ha
    funext j
    exact (ha j).eq.symm.trans ((he b).backward h j).eq
  obtain ⟨A,ha⟩ := (Finite.injective_iff_surjective.mp hinj) (fun j => (y j:ZMod m))
  refine ⟨A,?_⟩
  change Coeff m y (slotPoly A)
  rw [ha];exact all_coeff h hy

theorem roundtrip_inv (h : Valid m) (hy : Fits m N y) (hi : i < N) :
    forward m (backward m y) i = y i := by
  obtain ⟨A,ha⟩ := all_slots h hy
  exact (((ha.backward h).forward h ⟨i,hi⟩).val.symm.trans (ha ⟨i,hi⟩).val)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
