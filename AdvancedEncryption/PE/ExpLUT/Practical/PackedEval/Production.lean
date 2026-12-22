import PE.ExpLUT.Practical.PackedEval.Decode
import PE.ExpLUT.Practical.PackedEval.Bounded

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

variable {K : Pub} {q : Query} {C : Cipher}

/-- All online coefficient producers, including those consumed only
after evaluation. Repeated calls with the same arguments share a value. -/
structure Produced (K : Pub) (q : Query) (C : Cipher) : Prop where
  initial : ∀ j<60, Spectrum false (helper K q 0 j) (Compact.atD C.2.2.1 j)
  helper : ∀ e ∈ helperList, ∀ j<60, Spectrum false (PackedEval.helper K q e j)
    (Compact.atD C.2.2.2.1 (FinitePE.base calendar (g e) j))
  bottom : ∀ p<32, ∀ j<60, Spectrum false (bottomSlots K q p j) (FinitePE.bottom K C p j)
  compact : ∀ p<32, ∀ k<60, ∀ j<60, Spectrum true
    (compactSlots K q p k j (intt (bottomSlots K q p j)))
    (Compact.atD C.2.2.2.2.2 (compIndex p j k))
  anchor : ∀ j, Spectrum true (anchorSlots K q j) (C.1 j)
  message : Spectrum false (messageSlots K q) C.2.1

theorem producer (K : Pub) (q : Query) : Produced K q (ciphertext K q) :=
  ⟨fun _ hj => init_slots K q hj, fun _ he _ hj => helper_slots K q he hj,
    fun _ hp _ hj => bottom_slots K q hp hj,
    fun _ hp _ hk _ hj => comp_slots K q hp hj hk (bottom_slots K q hp hj).inverse,
    anchor_slots K q,msg_slots K q⟩

theorem from_enc {f : BlockSampler.Factors} {w : List Bool} {x : Attr calendar} {bit : Bool}
    (hc : enc f x bit K w = some C) :
    ∃ q : Query, q.x=x ∧ q.bit=bit ∧ Coins q f w ∧ Bounded q ∧
      ciphertext K q=C ∧ Produced K q C := by
  obtain ⟨q,hx,hb,h,he⟩ := split_enc hc
  exact ⟨q,hx,hb,h,h.bounded,he,he ▸ producer K q⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
