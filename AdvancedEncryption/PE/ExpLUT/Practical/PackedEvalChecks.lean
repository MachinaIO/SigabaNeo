import PE.ExpLUT.Practical.PackedEval.Guards
import PE.ExpLUT.Practical.PackedEval.Projection
import PE.ExpLUT.Practical.PackedEval.Production
import PE.ExpLUT.Practical.PackedEval.Limits
import PE.ExpLUT.Practical.PackedEval.Coordinates

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

open BlockSampler PreimageSampling
variable {K : Pub} {f : Factors} {T : Trap calendar} {w : List Bool}

/-- The public projection has no dependence on online rows. -/
theorem public_readout (K : Pub) (qs : Queries) (hr : r<2) (hj : j<60) :
    readout false (packedOutput K qs) (r*60+j) = evalPublic K date r j := by
  rw [packed_eq,← projection K 0 date]
  exact unpack_eq (recover (offline K qs hr hj) hj)

/-- Calendar evalPK and evalCT for arbitrary immutable inputs.
For n = 0 this gives both offline rows and no ciphertext obligations. -/
theorem calendar_graph (K : Pub) (qs : Fin n → Query) :
    let y := packedOutput K (pad qs)
    (∀ r<2, ∀ j<60, readout false y (r*60+j) = (evaluate K 0 date).1 r j) ∧
    (∀ i : Fin n, ∀ j<60, readout false y ((2+i.val)*60+j) =
      (evaluate K (ciphertext K (qs i)) date).2 j) := by
  rw [packed_eq]
  exact ⟨fun _ hr _ hj => (evaluation K qs).pk hr hj,fun i _ hj => (evaluation K qs).ct i hj⟩

/-- Physical output and exact decoded rows from the finite tape API.
The only success hypotheses are on the caller's Setup and Enc stages. -/
theorem calendar_indexed {xs : Fin n → Attr calendar} {bits : Fin n → Bool}
    {tapes : Fin n → List Bool} {cs : Fin n → Cipher}
    (hs : setup calendar f w = some (K,T))
    (he : ∀ i, enc f (xs i) (bits i) K (tapes i) = some (cs i)) :
    PublicCoins K w ∧ ∃ qs : Fin n → Query,
      (∀ i, (qs i).x=xs i ∧ (qs i).bit=bits i ∧ Coins (qs i) f (tapes i) ∧
         Bounded (qs i) ∧ ciphertext K (qs i) = cs i ∧ Produced K (qs i) (cs i)) ∧
      let y := packedOutput K (pad qs)
      Matches K cs y ∧
      (∀ r<2, ∀ j<60, readout false y (r*60+j) = evalPublic K date r j) ∧
      (∀ i : Fin n, ∀ j<60, readout false y ((2+i.val)*60+j) =
        (evaluate K (cs i) date).2 j) := by
  obtain ⟨hk,qs,hq,hm⟩ := from_tapes hs he
  refine ⟨hk,qs,?_,?_⟩
  · intro i
    obtain ⟨hx,hb,hc,hd⟩ := hq i
    exact ⟨hx,hb,hc,hc.bounded,hd,hd ▸ producer K (qs i)⟩
  rw [packed_eq]
  exact ⟨hm,fun _ hr _ hj => (hm.pk hr hj).trans (congrFun (congrFun (projected K 0) _) _),
    fun i _ hj => hm.ct i hj⟩

/-- Instantiation for an empty online vector, as used by KeyGen. -/
theorem no_queries (K : Pub) (r : Fin 2) (j : Fin 60) :
    readout false (packedOutput K (pad (n := 0) Fin.elim0)) (r.val*60+j.val) =
      (evaluate K 0 date).1 r j :=
  (calendar_graph K (n := 0) Fin.elim0).1 r r.isLt j j.isLt

theorem single_query (K : Pub) (q : Query) (j : Fin 60) :
    readout false (packedOutput K (pad (n := 1) (fun _ => q))) (120+j.val) =
      (evaluate K (ciphertext K q) date).2 j :=
  (calendar_graph K (n := 1) (fun _ => q)).2 0 j j.isLt

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
