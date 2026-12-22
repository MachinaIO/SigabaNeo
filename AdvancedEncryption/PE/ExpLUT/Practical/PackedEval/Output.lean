import PE.ExpLUT.Practical.PackedEval.Graph

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
variable {K : Pub} {qs : Queries} {C : Cipher}

/-- Row bounds only constrain the caller's storage, not the identities. -/
theorem offline (K : Pub) (qs : Queries) (hr : r<2) (hj : j<60) :
    Spectrum false (engine K qs r 0 j) ((evaluate K 0 date).1 r j) :=
  pub_row (engine_link (r := 0) (C := 0) (K := K) (qs := qs) (by intro h;omega)) hr hj

theorem online (K : Pub) (qs : Queries) (i : ℕ) (hj : j<60) :
    Spectrum false (engine K qs (2+i) 0 j)
      ((evaluate K (ciphertext K (qs i)) date).2 j) := by
  have h : Selects K qs (2+i) (ciphertext K (qs i)) := by
    intro _;rw [show 2+i-2=i by omega]
  exact query_row (engine_link h) (.inr rfl) (by omega) hj

def flattenGrid (X : Grid) (count : ℕ) : Memory :=
  store false fun p => X (p/60/count) (p/60%count) (p%60)

def output (K : Pub) (qs : Queries) := flattenGrid (engine K qs) 1

theorem result {A : R} (h : Spectrum false (engine K qs r 0 j) A) (hj : j<60) :
    Spectrum false (read false (output K qs) (r*60+j)) A := by
  unfold output flattenGrid
  apply Spectrum.store (big := false)
  rw [Nat.div_one,Nat.mod_one,show (r*60+j)/60=r by omega,show (r*60+j)%60=j by omega]
  exact h

theorem result_word {A : R} (h : Spectrum false (engine K qs r 0 j) A)
    (hj : j<60) (ht : t<15) (hi : i<N) :
    let m := tower false t
    let y := output K qs ((r*60+j)*P+t*N+i)
    y < m ∧ (y : ZMod m) =
      nttAt (psi m : ZMod m) (PackedRing.cast false (index_tower (big := false) ht).1 ∘ A) i := by
  have hx := result h hj _ (index_tower (big := false) ht).1 ⟨i,hi⟩
  rw [read_at _ _ _ ht,show offset false (r*60+j) t (⟨i,hi⟩:Fin N) =
    (r*60+j)*P+t*N+i by simp only [offset,width,N,P,Bool.false_eq_true,ite_false];ring] at hx
  exact ⟨hx.fit,hx.eq⟩

theorem recover {A : R} (h : Spectrum false (engine K qs r 0 j) A) (hj : j<60) :
    Enc false (read false (twoPass false true (output K qs)) (r*60+j)) A :=
  (result h hj).launch

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
