import PE.ExpLUT.Practical.PackedEval.Sources

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

open BlockSampler
variable {big : Bool} {X : Model big} {q : Query} {w : List Bool} {f : Factors}

structure Bounded (q : Query) : Prop where
  secret : Small true q.s 1
  anchor : ∀ j, Small true (q.err.1 j) 31
  message : Small false q.err.2.1 31
  init : ∀ j, Small false (q.err.2.2.1 j) 31
  helper : ∀ j, Small false (q.err.2.2.2.1 j) 31
  top : ∀ j, Small false (q.err.2.2.2.2.1 j) 31
  companion : ∀ j, Small true (q.err.2.2.2.2.2 j) 31

theorem Coins.bounded (h : Coins q f w) : Bounded q :=
  ⟨small_secret h, fun i => small_noise (h.anchor i), small_noise h.message,
    fun j => small_noise (h.init j), fun j => small_noise (h.helper j),
    fun j => small_noise (h.top j), fun j => small_noise (h.companion j)⟩

def packSigned (x : IP) (m : ℕ) := cudaForward m (smallSigned m x)

theorem signed_source (hx : Small big X k) (hk : k ≤ 31) :
    ∃ x : IP, (∀ i, |x i| ≤ k) ∧
      (∀ m ∈ towers big, ∀ i : Fin N, packSigned x m i = put big X m i) := by
  obtain ⟨x,hb,hx⟩ := signed_input hx hk
  exact ⟨x,hb,fun _ hm i => (canonical hx hm i).2⟩

theorem signed_unique {x : IP} (hx : ∀ i, |x i| ≤ 31) (he : ∀ i, X i = (x i : ZMod (modulus big)))
    (hm : m ∈ towers big) (i : Fin N) :
    packSigned x m i = put big X m i := by
  have h : Enc big (fun m => smallSigned m x) X := by
    intro t ht j
    simp only [smallSigned,dite_eq_left j.isLt,Fin.eta,Function.comp_apply,he,map_intCast]
    have h := abs_le.mp (hx j)
    exact signed_rep (valid ht) (by omega)
  exact (canonical h hm i).2

theorem indexed_error (h : noiseAt f w big a = some X) :
    ∃ x : IP, (∀ i, |x i| ≤ 31) ∧
      (∀ m ∈ towers big, ∀ i : Fin N, packSigned x m i = put big X m i) :=
  signed_source (small_noise h) le_rfl

theorem indexed_secret (h : Coins q f w) :
    ∃ x : IP, (∀ i, |x i| ≤ 1) ∧
      (∀ m ∈ towers true, ∀ i : Fin N, packSigned x m i = secretSlots q m i) :=
  signed_source h.bounded.secret (by decide)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
