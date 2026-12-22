import PE.ExpLUT.Practical.PackedEval.Public
import PE.ExpLUT.Practical.PackedEval.Noise

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

open BlockSampler
variable {K : Pub} {w : List Bool} {q : Query} {f : Factors}

theorem public_init_word (h : PublicCoins K w) (r : Fin 2) (hj : j<60) :
    Streamed false w (Slots.publicHelper 0 r j) ((toPublic K).init r j) := by
  have hs : side r = r := by fin_cases r <;> rfl
  change Streamed false _ _ (Compact.atD (K.2.2.1 (side r)) j)
  erw [hs,extract _ (show j < FinitePE.m calendar from hj)]
  rw [show Slots.publicHelper 0 r j = 265*30*Slots.noise+
    (initPos+r.val*60+j)*Slots.narrow by
      simp only [Slots.publicHelper,ite_true,Slots.init,Slots.message,Slots.anchors,
        show initPos=265+4*295+2 by rfl];ring]
  exact to_stream (h.init r ⟨_,hj⟩)

theorem public_top_word (h : PublicCoins K w) (hp : p<2) (hj : j<60) :
    Streamed false w (Slots.top+(p*60+j)*Slots.narrow) ((toPublic K).top p j) := by
  have ht : p*60+j < calendar.ell*FinitePE.m calendar := by change p*60+j < 2*60;omega
  have he : (toPublic K).top p j = K.2.2.2.2.1 ⟨_,ht⟩ := by
    change (if p < 2 then Compact.atD K.2.2.2.2.1 (p*60+j) else _) = _
    rw [ite_eq_left hp];exact extract _ ht
  rw [he,show Slots.top+(p*60+j)*Slots.narrow =
      265*30*Slots.noise+(topPos+(p*60+j))*Slots.narrow by
    unfold topPos;rw [helper_count,show Slots.top = 265*30*Slots.noise+
      (helperPos+2*2700)*Slots.narrow by decide +kernel];ring]
  exact to_stream (h.top ⟨_,ht⟩)

theorem public_anchor_word (h : PublicCoins K w) (j : Fin calendar.mB) :
    Streamed true w (Slots.anchors+2*(295+j.val)*Slots.narrow) (K.1 1 j) := by
  rw [show Slots.anchors+2*(295+j.val)*Slots.narrow = 265*30*Slots.noise+
    (calendar.mBar+2*(1*calendar.mB+j.val))*Slots.narrow by
      unfold Slots.anchors;change _ = 265*30*Slots.noise+(265+2*(1*295+j.val))*Slots.narrow;ring]
  exact to_stream (h.anchor j)

theorem public_message_word (h : PublicCoins K w) (r : Fin 2) :
    Streamed false w (Slots.message+r.val*Slots.narrow) (K.2.1 r) := by
  rw [show Slots.message+r.val*Slots.narrow =
    265*30*Slots.noise+(msgPos+r.val)*Slots.narrow by
      unfold Slots.message Slots.anchors;rw [show msgPos=265+4*295 by rfl];ring]
  exact to_stream (h.message r)

theorem init_noise (h : Coins q f w) (hj : j<60) :
    noiseAt f w false (Slots.helperError 0 j) = some (Compact.atD q.err.2.2.1 j) := by
  erw [extract _ (show j < FinitePE.m calendar from hj)]
  exact h.init ⟨_,hj⟩

theorem top_noise (h : Coins q f w) (hp : p<2) (hj : j<60) :
    noiseAt f w false (Slots.encTop+(p*60+j)*Slots.noise) =
      some (Compact.atD q.err.2.2.2.2.1 (p*60+j)) := by
  have ht : p*60+j < calendar.ell*FinitePE.m calendar := by change p*60+j < 2*60;omega
  erw [extract _ ht];exact h.top ⟨_,ht⟩

theorem ternary_coord (hi : i<N) (hk : k<128) :
    let u := i*128+k
    u < Slots.errors ∧ u/128=i ∧ u%128=k ∧ u*64=i*FinitePE.ub+k*64 := by
  rw [Slots.sizes.1];unfold N at hi;unfold Slots.errors;omega

theorem canonical {big : Bool} {X : Model big} {v : Buffer} (h : Enc big v X)
    (hm : m ∈ towers big) (i : Fin N) :
    v m i = toWords big X m i ∧ ntt v m i = put big X m i :=
  ⟨(h _ hm i).val.symm.trans (encoded big X _ hm i).val,
    (h.forward _ hm i).val.symm.trans (put_spec big X _ hm i).val⟩

theorem sampled {big : Bool} {X : Model big} (h : Streamed big w a X)
    (hm : m ∈ towers big) (i : Fin N) :
    ntt (read big (inputWords big w (a*64)) 0) m i = put big X m i :=
  (canonical h.encoded hm i).2

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
