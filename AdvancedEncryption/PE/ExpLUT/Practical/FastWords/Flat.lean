import PE.ExpLUT.Practical.FastWords.Layout
import PE.ExpLUT.Practical.FastWords.Loop
import PE.ExpLUT.Practical.FastWords.Bits
import PE.ExpLUT.Practical.FastWords.InPlace

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w : Inputs}

abbrev Buffer := ℕ → Packed

def trapBuffer (d : ℕ) (T : Trap p) : Buffer :=
  Function.extend (trapAddr (p := p)) (fun t => write <|
    sequential d false (fun l => realC (integer (T t.2.1 t.2.2 l).valMinAbs)) t.1)
    (fun _ => write c0)

def trapLoad (buf : Buffer) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :=
  read (buf ((j.val*p.mBar+i.val)*p.tau+k.val))

theorem trap_load (c : Config d I P w) :
    trapLoad (p := p) (trapBuffer d I.T) = trapScratch d I.T := by
  obtain ⟨_,a⟩ := c.fit
  funext j k i
  have he (l) := integer_eq (I.T i k l).valMinAbs
    (by rw [← Int.natCast_natAbs];have := trap_int c i k l;omega)
  rw [trapLoad,trapBuffer,show (j.val*p.mBar+i.val)*p.tau+k.val = trapAddr (p := p) (j,i,k) by rfl,
    trap_inj.extend_apply,sequential_forward a.length]
  simp only [he,trapScratch,trapC]

def startMatrix (w : Inputs) (buf : Buffer) (j : Fin p.n) : MatC p.mBar :=
  fun a b =>
    let gramC := accumulate c0 (fun k => (trapLoad (p := p) buf j k a).times
      (trapLoad (p := p) buf j k b).star) Finset.univ
    (if a = b then realC (scales w).b else c0).minus (gramC.scale (scales w).alpha)

theorem start_eq (c : Config d I P w) (j : Fin p.n) :
    startMatrix (p := p) w (trapBuffer d I.T) j = assembly d w I.T j := by
  funext a b
  simp only [startMatrix,trap_load c,assembly,gram]

def lowerBuffer (p : Params) (w : Inputs) (buf : Buffer) : Buffer :=
  Function.extend (lowerAddr (p := p)) (fun t => write <|
    factorLoop (startMatrix (p := p) w buf t.1) t.2.val.1 t.2.val.2)
    (fun _ => write c0)

def lowerLoad (buf : Buffer) (j : Fin p.n) (i k : Fin p.mBar) :=
  read (buf (j.val*tri p.mBar+tri i.val+k.val))

theorem lower_load (c : Config d I P w) (j : Fin p.n) (i k : Fin p.mBar) (h : k ≤ i) :
    lowerLoad (p := p) (lowerBuffer p w (trapBuffer d I.T)) j i k = lowerScratch d w I.T j i k := by
  rw [lowerLoad,lowerBuffer,show j.val*tri p.mBar+tri i.val+k.val =
    lowerAddr (p := p) (j,⟨(i,k),h⟩) by rfl,lower_inj.extend_apply,start_eq c,factor_loop]
  rfl

theorem accumulate_congr {x : C} {f g : Fin n → C} (S : Finset (Fin n))
    (h : ∀ i ∈ S, f i = g i) : accumulate x f S = accumulate x g S := by
  have he (l : List (Fin n)) (hl : ∀ i ∈ l, i ∈ S) (y : C) :
      l.foldl (fun v i => v.plus (f i)) y = l.foldl (fun v i => v.plus (g i)) y := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons,List.foldl_cons,h i (hl _ (by simp))]
      exact ih (fun j hj => hl j (by simp [hj])) _
  exact he _ (by simp) x

def seedInput (d : ℕ) (P : Profile p) (x : Seeds P) (i : SpectralSampler.Row p) :=
  sequential d false (fun l => realC ((integer (x (index i l)).valMinAbs).times
    (fraction (limb (2^16)))))

theorem seed_input (c : Config d I P w) (x : Seeds P) : seedInput d P x = whiteFFT d P x := by
  obtain ⟨_,a⟩ := c.fit
  have he (i) := integer_eq (x i).valMinAbs
    (by rw [← Int.natCast_natAbs];have := seed_int c.surrogate x i;omega)
  funext i
  simp only [seedInput,sequential_forward a.length,he,whiteFFT,whiteC]

def bySlot (p : Params) (w : Inputs) (t l : Buffer) (u : SpectralSampler.Row p → Fin p.n → C)
    (r : SpectralSampler.Row p) (j : Fin p.n) :=
  match r with
  | .inl i =>
    let m := accumulate c0 (fun k => (trapLoad (p := p) t j k i).times (u (.inr k) j)) Finset.univ
    accumulate (m.scale (scales w).cross)
      (fun k => (lowerLoad (p := p) l j i k).times (u (.inl k) j))
      (Finset.univ.filter fun k => k ≤ i)
  | .inr k => (u (.inr k) j).scale (scales w).bottom

theorem by_slot (c : Config d I P w) (x : Seeds P) :
    bySlot p w (trapBuffer d I.T) (lowerBuffer p w (trapBuffer d I.T)) (seedInput d P x) =
      applySlot d w I.T P x := by
  rw [seed_input c]
  funext r j
  cases r with
  | inr k => rfl
  | inl i =>
    rw [bySlot,trap_load c,applySlot,mix]
    apply accumulate_congr
    intro k hk
    rw [lower_load c j i k (Finset.mem_filter.mp hk).2]

def flatOutput (d : ℕ) (w : Inputs) (T : Trap p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  let t := trapBuffer d T
  let l := lowerBuffer p w t
  sequential d true (bySlot p w t l (seedInput d P x) i.1) i.2

theorem flat_eq (c : Config d I P w) (x : Seeds P) (i : Coordinate p) :
    flatOutput d w I.T P x i = output d w I.T P x i := by
  obtain ⟨_,a⟩ := c.fit
  simp only [flatOutput,by_slot c,sequential_backward a.length,output]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
