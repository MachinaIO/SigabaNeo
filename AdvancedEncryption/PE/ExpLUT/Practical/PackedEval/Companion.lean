import PE.ExpLUT.Practical.PackedEval.Encrypt

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
variable (K : Pub) (q : Query)
def stub (E C : Cipher) : Cipher :=
  (E.1,E.2.1,E.2.2.1,C.2.2.2.1,C.2.2.2.2.1,E.2.2.2.2.2)

theorem same_bottom (C D : Cipher) (h : C.2.2.2.1 = D.2.2.2.1)
    (h' : C.2.2.2.2.1 = D.2.2.2.2.1) (a j : ℕ) : bottom K C a j = bottom K D a j := by
  unfold bottom
  rw [h,h']

theorem stub_bottom (E C : Cipher) (a j : ℕ) :
    bottom K (stub E C) a j = bottom K C a j :=
  same_bottom K (stub E C) C rfl rfl a j

theorem companion_at (i : Fin (companions calendar)) :
    let a := i.val/2/30/60
    let y := bottom K (ciphertext K q) a (i.val/2/30%60)
    let z : Big := scale (Compact.digit calendar (i.val/2%30) y)
    let u := autCoeffs calendar.n (Compact.mask calendar a) q.s
    (ciphertext K q).2.2.2.2.2 i =
      negacyclicMul u ((toPublic K).compressed 0 i) + (toPublic K).compressed 1 i +
      q.err.2.2.2.2.2 i - (if i.val%2=0 then negacyclicMul u z else z) := by
  dsimp only
  rw [← stub_bottom K q.err]
  rfl

theorem comp_slots {bot : Buffer} (hp : p < 32) (hj : j < 60) (hk : k < 60)
    (hb : Enc false bot (bottom K (ciphertext K q) p j)) :
    Spectrum true (compactSlots K q p k j bot)
      (Compact.atD (ciphertext K q).2.2.2.2.2 (compIndex p j k)) := by
  have hs := rotate (put_spec true q.s) (shift p)
  erw [← (shift_ok hp).2.1] at hs
  have hv := ((put_spec true (Compact.atD q.err.2.2.2.2.2 (compIndex p j k))).add
    (public_comp K 1 p k j)).add (times_spec hs (public_comp K 0 p k j))
  obtain ⟨_,ht,ha,hu,hd,hc⟩ := offset_ok hp hj hk
  change compIndex p j k < companions calendar at ht
  erw [sum3] at hv
  have h := delta_digit (decide (k%2=0)) hv hs hb (by omega : k/2 < 30)
  simp only [deltaRef,decide_eq_true_eq] at h
  refine rel h ?_
  refine Eq.trans ?_ (extract (ciphertext K q).2.2.2.2.2 ht).symm
  refine Eq.trans ?_ (companion_at K q ⟨_,ht⟩).symm
  let t := compIndex p j k
  let U := fun a => autCoeffs calendar.n (Compact.mask calendar a) q.s
  let Z := fun a l d => (show Big from scale (Compact.digit calendar d (bottom K (ciphertext K q) a l)))
  let val := fun a l d c (y : Big) =>
    negacyclicMul (U a) ((toPublic K).compressed 0 t) + (toPublic K).compressed 1 t +
      y - (if c=(0:ℕ) then negacyclicMul (U a) (Z a l d) else Z a l d)
  refine Eq.trans (congrArg (val p j (k/2) (k%2)) (extract q.err.2.2.2.2.2 ht)) ?_
  change _ = val (t/2/30/60) (t/2/30%60) (t/2%30) (t%2) (q.err.2.2.2.2.2 ⟨_,ht⟩)
  change t/2/30/60=p at ha
  change t/2/30%60=j at hu
  change t/2%30=k/2 at hd
  change t%2=k%2 at hc
  rw [ha,hu,hd,hc]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
