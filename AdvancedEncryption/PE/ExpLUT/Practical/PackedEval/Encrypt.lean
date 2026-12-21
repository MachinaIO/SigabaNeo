import PE.ExpLUT.Practical.PackedEval.Producers

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
variable (K : Pub) (q : Query)

theorem sum3 {M : Type} [AddCommGroup M] (x y z : M) : x+y+z=z+y+x := by abel

theorem extract {α : Type} [Zero α] (v : Fin n → α) (hi : i < n) :
    Compact.atD v i = v ⟨i,hi⟩ := by rw [Compact.atD,dite_eq_left hi]

theorem rel {big : Bool} {x : Buffer} {A B : Model big} (h : Spectrum big x A)
    (e : A = B) : Spectrum big x B := e ▸ h

def charge (q : Query) (j : ℕ) : R := payloadRef (Compact.secret calendar q.s) 0 j

theorem init_slots (hj : j < 60) :
    Spectrum false (helper K q 0 j) (Compact.atD (ciphertext K q).2.2.1 j) := by
  have h := (((put_spec false (Compact.atD q.err.2.2.1 j)).add (public_init K 1 j)).add
    (times_spec (sec q) (public_init K 0 j))).sub ((sec q).payload 0 hj)
  erw [sum3] at h
  refine rel h ?_
  have hi : j < FinitePE.m calendar := hj
  refine Eq.trans ?_ (extract (ciphertext K q).2.2.1 hi).symm
  exact congrArg (fun z : R => negacyclicMul (Compact.secret calendar q.s) ((toPublic K).init 0 j) +
    (toPublic K).init 1 j + z - charge q j)
      (extract q.err.2.2.1 hi)

theorem helper_slots (he : e ∈ helperList) (hj : j < 60) :
    Spectrum false (helper K q e j)
      (Compact.atD (ciphertext K q).2.2.2.1 (FinitePE.base calendar (g e) j)) := by
  obtain ⟨hu,hb,hg,hr⟩ := selector_ok he hj
  have h := (((put_spec false (Compact.atD q.err.2.2.2.1 (selector e j))).add
    (public_helper K he hj 1)).add (times_spec (sec q) (public_helper K he hj 0))).sub
      ((sec q).payload e hj)
  erw [sum3] at h
  simp only [helper,ite_eq_right ((good_helper _).mp he).1.ne']
  refine rel h ?_
  rw [hb]
  refine Eq.trans ?_ (extract (ciphertext K q).2.2.2.1 hu).symm
  let val := fun (k j : ℕ) (z : R) => negacyclicMul (Compact.secret calendar q.s)
      ((toPublic K).H k 0 j) + (toPublic K).H k 1 j + z -
      (negacyclicMul (autCoeffs calendar.n k (Compact.secret calendar q.s))
        (Compact.gad calendar 0 j) + Compact.gad calendar 1 j)
  refine Eq.trans (congrArg (val (g e) j) (extract q.err.2.2.2.1 hu)) ?_
  change _ = val (calendar.helperIndices[selector e j/60]?.getD 1) (selector e j%60) (q.err.2.2.2.1 ⟨_,hu⟩)
  rw [hg,hr]

theorem symbol_bound (p : ℕ) : 8*symbol q p < N ∧ (2*N-1)*(8*symbol q p) < 2^32 := by
  unfold symbol N;split
  · rename_i h
    have : (q.x ⟨p,h⟩).val < 32 := (q.x ⟨p,h⟩).isLt
    omega
  · decide

theorem bottom_root (hp : p < 2) (hj : j < 60) :
    Spectrum false (bottomSlots K q p j) (bottom K (ciphertext K q) p j) := by
  have hv : p*60+j < calendar.ell*(2*calendar.tau) := by change p*60+j < 120;omega
  have he := (shift_ok (show p < 32 by omega)).1.mpr hp
  have h := ((put_spec false (Compact.atD q.err.2.2.2.2.1 (p*60+j))).sub
    (times_spec (sec q) (public_top K (by omega : p < 32) hj))).add
    (((sec q).payload 0 hj).move (symbol_bound q p).1)
  erw [show ∀ x y z : R, x-y+z=z-y+x by intros;abel] at h
  simp only [bottomSlots,he,ite_true]
  refine rel h ?_
  rw [bottom,ite_eq_left (show p < calendar.ell from hp)]
  refine Eq.trans ?_ (extract (ciphertext K q).2.2.2.2.1 hv).symm
  let val := fun a l (z : R) => negacyclicMul (Compact.mono (8*symbol q a) 1)
    (charge q l) -
    negacyclicMul (Compact.secret calendar q.s) ((toPublic K).top a l) +
    z
  refine Eq.trans (congrArg (val p j) (extract q.err.2.2.2.2.1 hv)) ?_
  change _ = val ((p*60+j)/60) ((p*60+j)%60) (q.err.2.2.2.2.1 ⟨_,hv⟩)
  rw [show (p*60+j)/60=p by omega,show (p*60+j)%60=j by omega]

theorem bottom_slots (hp : p < 32) (hj : j < 60) :
    Spectrum false (bottomSlots K q p j) (bottom K (ciphertext K q) p j) := by
  by_cases h : p < 2
  · exact bottom_root K q h hj
  have ha := shift_ok hp
  have he := (ha.2.2 (by omega)).2
  erw [bottom,ite_eq_right (show ¬p < calendar.ell from h),shift_eq hp (by omega),ha.2.1]
  simp only [bottomSlots,ite_eq_right (mt ha.1.mp h)]
  exact rotate ((public_helper K he hj 1).sub (helper_slots K q he hj)) _

theorem anchor_slots (j : Fin calendar.mB) :
    Spectrum true (anchorSlots K q j) ((ciphertext K q).1 j) := by
  have h := ((put_spec true (q.err.1 j)).add (put_spec true (K.1 1 j))).add
    (times_spec (put_spec true q.s) (put_spec true (K.1 0 j)))
  erw [sum3] at h;exact h

theorem msg_slots :
    Spectrum false (messageSlots K q) (ciphertext K q).2.1 := by
  have h := ((put_spec false q.err.2.1).add (times_spec (sec q) (put_spec false (K.2.1 0)))).add
    (put_spec false (K.2.1 1))
  erw [show ∀ x y z : R, x+y+z=y+z+x by intros;abel] at h
  change Spectrum false _ (negacyclicMul (Compact.secret calendar q.s) (K.2.1 0) +
    K.2.1 1 + q.err.2.1 + Compact.mono 0 (Compact.payload calendar.q q.bit))
  erw [messageSlots]
  cases he : q.bit
  · have hz : (Compact.mono 0 (Compact.payload calendar.q false) : R) = 0 := by
      funext i;simp [Compact.mono,Compact.payload]
    erw [hz,add_zero];exact h
  · exact h.add half_message.forward

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
