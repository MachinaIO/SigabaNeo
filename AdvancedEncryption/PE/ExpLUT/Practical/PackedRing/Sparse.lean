import PE.ExpLUT.Practical.PackedRing.Payload

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling
variable {p : ℕ}

def mac (m v x y : ℕ) := plus m v (mul64 m x y)

def keyWord (V old : Memory) (a : ℕ) :=
  let t := a/N
  let m := tower false t
  let s := mac m (old a) (V (2*t*P+a)) (weight (2*t) m)
  mac m s (V ((2*t+1)*P+a)) (weight (2*t+1) m)

theorem sparse_weight (ht : t < 15) (hd : d < 30) (hn : d/2 ≠ t) :
    weight d (tower false t) = 0 := by
  have h₁ := index_tower (big := false) ht
  have h₂ := index_tower (big := false) (t := d/2) (show d/2 < 15 by omega)
  have hg : tower false t ≠ tower false (d/2) := by
    intro he
    exact hn (h₂.2.symm.trans ((congrArg (index false) he.symm).trans h₁.2))
  have hm : tower false t ∈ calendar.qPrimes := h₁.1
  rw [weight,extend,ite_eq_left hm,initWeight]
  exact ite_eq_right hg

theorem key_address (ht : t < 15) (hi : i < N) :
    let a := t*N+i
    a < P ∧ a/N = t ∧ 2*t*P+a < 30*P ∧ (2*t+1)*P+a < 30*P ∧ 30*P < 2^31 := by
  unfold N P at *;omega

theorem ntt_g (A : Digits calendar) (hm : m ∈ towers false) (i : ℕ) :
    nttAt (psi m:ZMod m) (cast false hm ∘ G A) i =
    ∑ j : Fin calendar.tau, nttAt (psi m:ZMod m) (cast false hm ∘ A j) i *
      cast false hm (crtWeight calendar j) := by
  have H (f : ZMod calendar.q →+* ZMod m) :
      nttAt (psi m:ZMod m) (f ∘ G A) i =
      ∑ j : Fin calendar.tau, nttAt (psi m:ZMod m) (f ∘ A j) i * f (crtWeight calendar j) := by
    simp only [nttAt,G,Function.comp_apply,Finset.sum_apply,map_sum,Pi.smul_apply,
      smul_eq_mul,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  exact H (cast false hm)

theorem key_rep {V old : Memory} {A : Digits calendar} {B : Compact.R calendar}
    (hv : ∀ j : Fin calendar.tau, Spectrum false (read false V j.val) (A j))
    (ho : Spectrum false (read false old 0) B) (ht : t < 15) (i : Fin N) :
    let m := tower false t
    let hm := (index_tower (big := false) ht).1
    Rep m (keyWord V old (t*N+i)) (nttAt (psi m:ZMod m) (cast false hm ∘ B) i +
        nttAt (psi m:ZMod m) (cast false hm ∘ G A) i) := by
  let m := tower false t
  have hm := (index_tower (big := false) ht).1
  let j : Fin calendar.tau := ⟨2*t,by change 2*t<30;omega⟩
  let k : Fin calendar.tau := ⟨2*t+1,by change 2*t+1<30;omega⟩
  have hjk : j ≠ k := fun h => by have he : 2*t=2*t+1 := congrArg Fin.val h;omega
  let f := fun d : Fin calendar.tau => nttAt (psi m:ZMod m) (cast false hm ∘ A d) i *
    cast false hm (crtWeight calendar d)
  have hs : ∑ d, f d = f j + f k := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j,k} : Finset (Fin calendar.tau))),
      Finset.sum_pair hjk]
    intro d _ h
    have hd : d.val < 30 := d.isLt
    have hn : d.val/2 ≠ t := by
      intro he
      apply h
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,j,k]
      omega
    have e := (weight_cast hm hd).eq
    rw [sparse_weight ht hd hn,Nat.cast_zero] at e
    exact mul_eq_zero_of_right _ e.symm
  have hw (d : Fin calendar.tau) : Rep m
      (mul64 m (V (d.val*P+(t*N+i))) (weight d.val m)) (f d) := by
    have he := hv d _ hm i
    rw [read_at _ _ _ ht,show offset false d.val t i = d.val*P+(t*N+i) by
      simp only [offset,width,Bool.false_eq_true,ite_false,P,N];ring] at he
    exact he.wide (weight_cast hm d.isLt) (valid hm)
  have hb := ho _ hm i
  rw [read_at _ _ _ ht,offset,zero_mul,zero_add] at hb
  dsimp only
  rw [keyWord,(key_address ht i.isLt).2.1,ntt_g,hs,← add_assoc _ (f j) (f k)]
  simp only [mac]
  exact (hb.plus (hw j) (valid hm)).plus (hw k) (valid hm)

theorem key_correction {V old : Memory} {A : Digits calendar} {B : Compact.R calendar}
    (hv : ∀ j : Fin calendar.tau, Spectrum false (read false V j.val) (A j))
    (ho : Spectrum false (read false old 0) B) :
    Spectrum false (read false (keyWord V old) 0) (B + G A) := by
  intro m hm i
  obtain ⟨ht,h⟩ := tower_index hm
  have he := key_rep hv ho ht i
  dsimp only at he
  generalize (index false m) = t at ht h he
  subst m
  rw [read_at _ _ _ ht]
  have hf (A B : Model false) :
      nttAt (psi (tower false t):ZMod (tower false t)) (cast false hm ∘ (A+B)) i =
      nttAt (psi (tower false t):ZMod (tower false t)) (cast false hm ∘ A) i +
      nttAt (psi (tower false t):ZMod (tower false t)) (cast false hm ∘ B) i := by
    simp only [nttAt,Function.comp_apply,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  erw [hf B (G A)]
  rw [offset,zero_mul,zero_add]
  exact he

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
