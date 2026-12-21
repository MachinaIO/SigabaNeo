import PE.ExpLUT.Practical.PackedEval.Consumer
import PE.ExpLUT.Practical.PackedEval.Sources

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

open BlockSampler PreimageSampling
variable {K : Pub} {w : List Bool} {f : Factors} {T : Trap calendar}

def pad (qs : Fin n → Query) : Queries := fun i =>
  if h : i<n then qs ⟨i,h⟩ else ⟨fun _ => ⟨0,by decide⟩,false,0,0⟩

theorem unpad (qs : Fin n → Query) (i : Fin n) : pad qs i = qs i := by
  rw [pad,dite_eq_left i.isLt]

/-- Logical row relation in the exact packed output layout. -/
structure Matches (K : Pub) (cs : Fin n → Cipher) (out : Memory) : Prop where
  publicRows : ∀ r<2, ∀ j<60,
    Spectrum false (read false out (r*60+j)) ((evaluate K 0 date).1 r j)
  queryRows : ∀ i : Fin n, ∀ j<60,
    Spectrum false (read false out ((2+i.val)*60+j)) ((evaluate K (cs i) date).2 j)

theorem evaluation (K : Pub) (qs : Fin n → Query) :
    Matches K (fun i => ciphertext K (qs i)) (output K (pad qs)) := by
  refine ⟨fun _ hr _ hj => result (offline K _ hr hj) hj,?_⟩
  intro i j hj
  have h := result (online K (pad qs) i hj) hj
  rw [unpad] at h;exact h

theorem from_tapes {xs : Fin n → Attr calendar} {bits : Fin n → Bool}
    {tapes : Fin n → List Bool} {cs : Fin n → Cipher}
    (hs : setup calendar f w = some (K,T))
    (he : ∀ i, enc f (xs i) (bits i) K (tapes i) = some (cs i)) :
    PublicCoins K w ∧ ∃ qs : Fin n → Query,
      (∀ i, (qs i).x=xs i ∧ (qs i).bit=bits i ∧ Coins (qs i) f (tapes i) ∧
        ciphertext K (qs i) = cs i) ∧
      Matches K cs (output K (pad qs)) := by
  choose qs h using fun i => split_enc (he i)
  refine ⟨split_setup hs,qs,h,?_⟩
  have hu : (fun i => ciphertext K (qs i)) = cs := funext fun i => (h i).2.2.2
  rw [← hu];exact evaluation K qs

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
