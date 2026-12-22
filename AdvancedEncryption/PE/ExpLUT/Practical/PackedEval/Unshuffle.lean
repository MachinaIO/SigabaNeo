import PE.ExpLUT.Practical.PackedEval.Mac

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
def cc (K : Pub) (C : Cipher) (i t : ℕ) :=
  if i<2 then (toPublic K).compressed i t else Compact.atD C.2.2.2.2.2 t

def hiTerms (K : Pub) (C : Cipher) (A : State) (p i j : ℕ) :=
  ∑ d : Fin calendar.tau, Compact.product calendar (fun _ k =>
    Compact.dc calendar (cc K C i (Compact.offset calendar p j d (k/calendar.tau)))
      (k%calendar.tau)) A.1 0 (calendar.tau+d.val)

theorem unshuffle (K : Pub) (C : Cipher) (A : State) (p i j : ℕ) :
    (∑ k ∈ Finset.range 60, hiRef K C A p i j k) = hiTerms K C A p i j := by
  let f := fun d side digit => negacyclicMul
    (Compact.dc calendar (cc K C i (Compact.offset calendar p j d side)) digit)
    (Compact.dec calendar digit (A.1 side (30+d)))
  rw [← sum_seq]
  refine Eq.trans ?_ (pair_sum f)
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : Compact.offset calendar p j (k.val/2) (k.val%2) = compIndex p j k := by
    change ((p*60+j)*30+k.val/2)*2+k.val%2=(p*60+j)*60+k.val;omega
  simp only [f,he]
  rfl

theorem mac_identity (K : Pub) (C : Cipher) (A : State) (p i j : ℕ) :
    lowRef K C A p i j + (∑ k ∈ Finset.range 60, hiRef K C A p i j k) =
    want (FinitePE.multiply K C p A) i j := by
  rw [unshuffle]
  by_cases h : i<2
  · simp only [want,lowRef,hiTerms,cc,ite_eq_left h,lowTerm,zero_add]
    rfl
  · simp only [want,lowRef,hiTerms,cc,ite_eq_right h,lowTerm,zero_add]
    rw [← Finset.sum_add_distrib]
    rfl

theorem mac_link {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}
    (hc : Selects K qs r C) (hx : Linked X b r A) (hp : p < 32) :
    Linked (macs K qs X p 60) b r (FinitePE.multiply K C p A) :=
  fun _ hi _ hj => rel (macs_spec hc hx hi hp hj le_rfl) (mac_identity ..)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
