import PE.ExpLUT.Practical.PackedSampler.Indexed

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (actual master Rounded encodeAnchor complete)
variable {ms : Master} {x : RowC} {a : Active} {z : Noise}
variable {f : Factors} {w tape : List Bool} {S : Draws calendar}

theorem gpv_order (q : Tower calendar) (r : Fin calendar.n) (d : Place calendar) :
    (Gadget.order calendar (q,r,d)).val=2*(q.val*N+r.val)+d.val := by
  rcases PackedRing.places_two d with h|h <;> rw [h]
  · change 0+2*r.val+(32768*2)*q.val=_
    change _ = 2*(q.val*32768+r.val)+0
    omega
  · change 1+2*r.val+(32768*2)*q.val=_
    change _ = 2*(q.val*32768+r.val)+1
    omega

theorem pair_layout (q : Tower calendar) (r : Fin calendar.n) (d : Place calendar) :
    digitAddr (q.val*N+r.val) d.val =
      (layout calendar_algOK (q,d)).val*N+r.val := by
  have hr : r.val<N := r.isLt
  change digitAddr _ _ = (d.val+2*q.val)*N+r.val
  unfold digitAddr N at *;omega

theorem transfer (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (ht : master f w=some I.T) (hl : l<c) (hal : a l=true) (rp : ℕ)
    (hx : Holds x l (whiteRows z)) (words : Coordinate calendar → List Bool)
    (y : PackedRing.AnchorInt)
    (hy : ∀ u, FiniteSampler.sample (actual.rounding
      (readCenter ms rp a c x l u)) (words u)=some (y u))
    (hs : (FiniteSampler.steps actual (syndrome I (encodeAnchor y))
      (GPV.schedule calendar) ⟨0,0⟩).read tape = some S) :
    let v := syndrome I (encodeAnchor y)
    let anchors := complete I.T y v S
    Rounded I z y words ∧ (∀ u, |y u|<2^61) ∧
      (∀ d r, |PackedRing.liftedDigits v S d r|≤1000000) ∧
      (∀ u, |anchors u|<2^63) ∧ row I (encodeAnchor anchors)=I.u := by
  have hy' : Rounded I z y words := fun u => (congrFun (replay h hl hal rp hx words) u).symm.trans (hy u)
  exact ⟨hy',PackedRing.round_bounds ha hy',
    PackedRing.lifted_range (PackedRing.tape_reached hs),
    PackedRing.complete_safe ht ha hy' hs,PackedRing.complete_preimage I ht y hs⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
