import PE.ExpLUT.Practical.PackedEval.Slots

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
open BlockSampler
variable {f : Factors} {K : Pub} {q : Query} {s : ℕ} {w : List Bool} {big : Bool}

def noiseAt (f : Factors) (w : List Bool) (big : Bool) (z : ℕ) :=
  noisePoly f N (modulus big) calendar.sigmaChi (some 31) w (z*64)
def ternary (w : List Bool) (i : Fin calendar.n) : Option (ZMod calendar.Q) := do
  let x ← bounded w (i.val*FinitePE.ub) 3
  return (x : ZMod calendar.Q)-1

structure Coins (q : Query) (f : Factors) (w : List Bool) : Prop where
  secret : ∀ i, ternary w i = some (q.s i)
  anchor : ∀ j : Fin calendar.mB, noiseAt f w true (Slots.errors+j.val*Slots.noise) = some (q.err.1 j)
  message : noiseAt f w false (Slots.errors+295*Slots.noise) = some q.err.2.1
  init : ∀ j : Fin (FinitePE.m calendar), noiseAt f w false (Slots.encInit+j.val*Slots.noise) = some (q.err.2.2.1 j)
  helper : ∀ j : Fin (helpers calendar), noiseAt f w false (Slots.encHelper+j.val*Slots.noise) = some (q.err.2.2.2.1 j)
  top : ∀ j : Fin (calendar.ell*FinitePE.m calendar), noiseAt f w false (Slots.encTop+j.val*Slots.noise) = some (q.err.2.2.2.2.1 j)
  companion : ∀ j : Fin (companions calendar), noiseAt f w true (Slots.encCompact+j.val*Slots.noise) = some (q.err.2.2.2.2.2 j)

theorem split_enc {x : Attr calendar} {b : Bool} {C : Cipher} (h : enc f x b K w = some C) :
    ∃ q : Query, q.x=x ∧ q.bit=b ∧ Coins q f w ∧ ciphertext K q = C := by
  simp only [FinitePE.enc,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨a,ha,v,hv,y,hy,z,hz,u,hu,t,ht,c,hc,he⟩ := h
  refine ⟨⟨x,b,a,(v,y,z,u,t,c)⟩,rfl,rfl,⟨gather_at ha,?_,?_,?_,?_,?_,?_⟩,he⟩
  · intro j
    rw [noiseAt,show (Slots.errors+j.val*Slots.noise)*64 =
      calendar.n*FinitePE.ub+j.val*calendar.n*FinitePE.db by
      rw [Slots.sizes.2.1,Slots.sizes.1];change (32768*128+j.val*(32768*384))*64 =
        32768*(128*64)+j.val*32768*(384*64);ring]
    exact gather_at hv j
  · exact hy
  · intro j;have h := gather_at hz j
    unfold noiseAt
    rw [show (Slots.encInit+j.val*Slots.noise)*64 =
      calendar.n*FinitePE.ub+(calendar.mB+1+j.val)*calendar.n*FinitePE.db by
      rw [Slots.sizes.2.1,Slots.sizes.1];change (32768*128+296*(32768*384)+j.val*(32768*384))*64 =
        32768*(128*64)+(295+1+j.val)*32768*(384*64);ring]
    exact h
  · intro j;have h := gather_at hu j
    unfold noiseAt
    rw [show (Slots.encHelper+j.val*Slots.noise)*64 =
      calendar.n*FinitePE.ub+(calendar.mB+1+FinitePE.m calendar+j.val)*calendar.n*FinitePE.db by
      rw [Slots.sizes.2.1,Slots.sizes.1];norm_num [Slots.encHelper, Slots.encInit,Slots.noise,
        Slots.errors,show calendar.n = 32768 by rfl,show calendar.mB = 295 by rfl,
        show FinitePE.m calendar=60 by rfl];ring]
    exact h
  · intro j;have h := gather_at ht j
    unfold noiseAt
    rw [show (Slots.encTop+j.val*Slots.noise)*64 =
      calendar.n*FinitePE.ub+(calendar.mB+1+FinitePE.m calendar+helpers calendar+j.val)*calendar.n*FinitePE.db by
      rw [Slots.sizes.2.1,Slots.sizes.1,helper_count];norm_num [Slots.encTop,Slots.encHelper,
        Slots.encInit,Slots.noise,Slots.errors,show calendar.n = 32768 by rfl,
        show calendar.mB = 295 by rfl,show FinitePE.m calendar=60 by rfl];ring]
    exact h
  · intro j;have h := gather_at hc j
    unfold noiseAt
    rw [show (Slots.encCompact+j.val*Slots.noise)*64 =
      calendar.n*FinitePE.ub+(calendar.mB+1+FinitePE.m calendar+helpers calendar+
        calendar.ell*FinitePE.m calendar+j.val)*calendar.n*FinitePE.db by
      rw [Slots.sizes.2.1,Slots.sizes.1,helper_count];norm_num [Slots.encCompact,Slots.encTop,
        Slots.encHelper,Slots.encInit,Slots.noise,Slots.errors,show calendar.n = 32768 by rfl,
        show calendar.ell=2 by rfl,show calendar.mB = 295 by rfl,show FinitePE.m calendar=60 by rfl];ring]
    exact h

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
