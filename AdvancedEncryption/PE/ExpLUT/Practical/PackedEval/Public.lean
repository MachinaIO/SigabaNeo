import PE.ExpLUT.Practical.PackedEval.Coins
import PE.ExpLUT.Practical.PackedEval.Encrypt

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
open BlockSampler PreimageSampling
variable {f : Factors} {K : Pub} {T : Trap calendar} {w : List Bool} {big : Bool}

/-- Setup counts slots after the trapdoor matrix. The packed ABI uses word offsets. -/
abbrev startBits := calendar.mBar*calendar.tau*calendar.n*FinitePE.db
abbrev fieldBits := calendar.qPrimes.length*calendar.n*FinitePE.ub
abbrev msgPos := calendar.mBar+4*calendar.mB
abbrev initPos := msgPos+2
abbrev helperPos := initPos+2*FinitePE.m calendar
abbrev topPos := helperPos+2*helpers calendar
abbrev compactPos := topPos+calendar.ell*FinitePE.m calendar

def sampleAt (big : Bool) (w : List Bool) (a : ℕ) :=
  rns N (modulus big) (towers big) w (startBits+a*fieldBits)

structure PublicCoins (K : Pub) (w : List Bool) : Prop where
  anchor : ∀ j : Fin calendar.mB, sampleAt true w (calendar.mBar+2*(1*calendar.mB+j.val)) =
    some (K.1 1 j)
  message : ∀ r : Fin 2, sampleAt false w (msgPos+r.val) = some (K.2.1 r)
  init : ∀ (r : Fin 2) (j : Fin (FinitePE.m calendar)),
    sampleAt false w (initPos+r.val*FinitePE.m calendar+j.val) = some (K.2.2.1 r j)
  helper : ∀ (r : Fin 2) (j : Fin (helpers calendar)),
    sampleAt false w (helperPos+(j.val/FinitePE.m calendar*2+r.val)*FinitePE.m calendar+
      j.val%FinitePE.m calendar) = some (K.2.2.2.1 r j)
  top : ∀ j : Fin (calendar.ell*FinitePE.m calendar),
    sampleAt false w (topPos+j.val) = some (K.2.2.2.2.1 j)
  companion : ∀ (r : Fin 2) (j : Fin (companions calendar)),
    sampleAt true w (compactPos+2*(r.val*companions calendar+j.val)) = some (K.2.2.2.2.2 r j)

theorem split_setup (h : setup calendar f w = some (K,T)) : PublicCoins K w := by
  simp only [setup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨t,_,_,_,A,ha,D,hd,I,hi,H,hh,Y,hy,Z,hz,hk,_⟩ := h
  subst K
  refine ⟨?_,gather_at hd,fun r => gather_at (gather_at hi r),
    fun r => gather_at (gather_at hh r),gather_at hy,fun r => gather_at (gather_at hz r)⟩
  intro j
  have h := gather_at (gather_at ha 1) j
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Fin.val_one,one_ne_zero,
    ite_false] at h
  obtain ⟨u,hu,he⟩ := h
  exact hu.trans (congrArg some he)

structure Streamed (big : Bool) (w : List Bool) (a : ℕ) (X : Model big) : Prop where
  accepted : rns N (modulus big) (towers big) w (a*64) = some X
  encoded : Enc big (PackedRing.read big (inputWords big w (a*64)) 0) X

theorem to_stream {X : Model big} (h : sampleAt big w a = some X) :
    Streamed big w (265*30*Slots.noise+a*Slots.narrow) X := by
  have hs : (265*30*Slots.noise+a*Slots.narrow)*64 = startBits+a*fieldBits := by
    change (265*30*(32768*384)+a*(491520*128))*64 =
      265*30*32768*(384*64)+a*(15*32768*(128*64));ring
  constructor <;> rw [hs]
  · exact h
  · exact input_enc h

theorem public_helper_word (h : PublicCoins K w) (r : Fin 2)
    (he : e ∈ helperList) (hj : j < 60) :
    Streamed false w (Slots.publicHelper e r j) ((toPublic K).H (g e) r j) := by
  obtain ⟨hu,hb,hg,hr⟩ := selector_ok he hj
  have hs := to_stream (h.helper r ⟨_,hu⟩)
  have hh := (Slots.helper_select he r.isLt hj).1
  have heq : Slots.publicHelper e r j =
      265*30*Slots.noise+(helperPos+(selector e j/60*2+r.val)*60+selector e j%60)*Slots.narrow := by
    rw [hh]
    change (265*30*Slots.noise+265*Slots.narrow+4*295*Slots.narrow+2*Slots.narrow+
      2*60*Slots.narrow)+_ = _
    rw [show helperPos = 265+4*295+2+2*60 by rfl];ring
  rw [heq]
  have hs' : side r = r := by fin_cases r <;> rfl
  change Streamed false _ _ (Compact.atD (K.2.2.2.1 (side r)) (FinitePE.base calendar (g e) j))
  erw [hs',hb,extract _ hu]
  exact hs

theorem public_comp_word (h : PublicCoins K w) (r : Fin 2)
    (hp : p<32) (hk : k<60) (hj : j<60) :
    Streamed true w (Slots.publicCompact r p k j) ((toPublic K).compressed r (compIndex p j k)) := by
  have ht : compIndex p j k < companions calendar := (offset_ok hp hj hk).2.1
  have hh := to_stream (h.companion r ⟨_,ht⟩)
  have he : Slots.publicCompact r p k j =
      265*30*Slots.noise+(compactPos+2*(r.val*companions calendar+compIndex p j k))*Slots.narrow := by
    unfold compactPos topPos
    rw [helper_count,show companions calendar=115200 by rfl]
    unfold Slots.publicCompact
    rw [show Slots.compact=265*30*Slots.noise+
        (helperPos+2*2700+calendar.ell*FinitePE.m calendar)*Slots.narrow by decide +kernel]
    ring
  rw [he]
  have hs' : side r = r := by fin_cases r <;> rfl
  change Streamed true _ _ (Compact.atD (K.2.2.2.2.2 (side r)) (compIndex p j k))
  erw [hs',extract _ ht];exact hh

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
