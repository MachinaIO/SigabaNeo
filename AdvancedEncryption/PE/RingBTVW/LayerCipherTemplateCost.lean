import SigabaNeoStd.Lattices.ProgAlgo.FhatGenTape
import PE.RingBTVW.LayerCipherRows
import PE.RingBTVW.LayerSetupCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM Fresh Family

namespace BggLoaderCost

private abbrev rowWidth (N K : ℕ) := lenA N K (K+1) 1
private abbrev jointWidth (N K : ℕ) := rowWidth N K + rowWidth N K + N*K
private abbrev bundleWidth (N K : ℕ) :=
  (2*((2*(K+1))*((K+1)*N)))*jointWidth N K

/-- An upper bound for the literals installed by the ciphertext gate with r public rows. -/
private def gateLimit (N K r : ℕ) :=
  let k := K+1
  let L := rowWidth N K
  r + 2 + K + N + N*K + 2*k + L + (lenA N K k r+L+N*K) + r*(2*k)*N + 2*k*N + k + 2*k*(2*k*(N*K)) + k*L

private theorem gate_fits (N K r : ℕ) (gad : List Bool) (hg : gad.length = lenA N K (K+1) r)
    (i : Fin 132) : (cipherGateStore N K (K+1) r gad i).length ≤ gateLimit N K r := by
  unfold cipherGateStore
  dsimp only
  split
  · simp
  · split <;> simp [gateLimit,length_zeroW,length_oneW,rowWidth,hg] <;> (try split) <;>
      (try simp only [List.length_replicate,List.length_nil]) <;> omega

/-- Bound every word-register template, including the two full operand banks. -/
def wireLimit (N K W count V slot : ℕ) :=
  let k := K+1
  V + k + (K+2) + k*V + (K+2)*V + (K+3)*V + K + 2 + (2*k*N+1) +
  N*V + N*(k*V) + 2*k + (2*k*N+1)*(k*V) + N + K*V +
  2*(N*(k*V)) + 2*k*(N*(k*V)) + count + slot + (W+1)*slot + 2*((W+1)*slot) + W

theorem wire_fits (S n N K count V slot : ℕ) (one zero : List Bool)
    (h1 : one.length = V) (h0 : zero.length ≤ V) (i : Fin 120) :
    (wireTemplates S n N K count V slot one zero i).length ≤
      wireLimit N K (operandWidth S n) count V slot := by
  have hz := Nat.mul_le_mul_left (K+1) h0
  have hh := FhatGen.treeHeight_le N (K+1)
  have := Nat.mul_le_mul_right V (Nat.sub_le N 1)
  unfold wireTemplates
  dsimp only
  split <;> simp only [List.length_replicate,List.length_cons,List.length_nil,
    List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,h1,wireLimit] <;> omega

private def templateLimit (S n N K : ℕ) :=
  gateLimit N K 1 + jointWidth N K +
    wireLimit N K (operandWidth S n) (3+n*(S*1020)) (jointWidth N K) (bundleWidth N K)

private theorem template_fits (S n N K : ℕ) (i : Fin 256) :
    (bggTemplate S n N K i).length ≤ templateLimit S n N K := by
  unfold bggTemplate enc
  split
  · exact (gate_fits N K 1 _ (by simp [lenA,length_gadW]) _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  split
  · simp only [List.length_replicate]; exact (Nat.le_add_left (jointWidth N K) _).trans (Nat.le_add_right ..)
  split
  · have one : (simOneW N K (K+1) 1 (gadW N K (K+1))).length = jointWidth N K := by
      simp [jointWidth,rowWidth,simOneW,length_jointW,length_gadW,lenA,length_oneW]
    have slot : (Enum.list (α := BI N (K+1))).length * jointWidth N K = bundleWidth N K := by
      simp only [bundleWidth,Enum.length_prod,RingBTVW.Algo.len_fin]
    have zero := (stepSpec_simTop N K (K+1) 1).len
    apply le_trans (wire_fits _ _ _ _ _ _ _ _ _ one (zero _ _ (by simp) (by simp)).le _)
    rw [slot]; exact Nat.le_add_left ..
  · simp

theorem template_size_upper (S : ℕ) :
    ∃ L : ℕ → ℕ, PolyCost L 17 ∧ ∀ n i,
      (bggTemplate S n (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)) i).length ≤ L n := by
  refine ⟨_, ?_, fun n i => template_fits S n _ _ i⟩
  have hn := ring_upper S
  have hk := width_upper S
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  unfold templateLimit gateLimit wireLimit operandWidth bundleWidth jointWidth rowWidth lenA
  apply PolyCost.weaken
  · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
  · decide

private abbrev gswWidth (N K : ℕ) := lenA N K (K+1) 2 + rowWidth N K + N*K

theorem gswGadget_length (N K k : ℕ) : (gswGadW N K k).length = lenA N K k 2 := by
  rw [gswGadW_eq,List.length_append,List.length_append,length_gadW,length_zeroW,List.length_take,length_gadW,lenA]
  rw [min_eq_left (Nat.mul_le_mul_right _ (by omega))]
  ring

theorem gswConstant_length (N K k : ℕ) :
    (gswConstant N K k).length = lenA N K k 2 + lenA N K k 1 + N*K := by
  simp [gswConstant,simOneW,length_jointW,gswGadget_length,length_oneW]

private def gswLimit (S n N K : ℕ) :=
  gateLimit N K 2 + gswWidth N K +
    wireLimit N K (operandWidth S n) (3+n*(S*1020)) (gswWidth N K) (gswWidth N K)

private theorem gsw_fits (S n N K : ℕ) (i : Fin 256) :
    (gswTemplate S n N K i).length ≤ gswLimit S n N K := by
  unfold gswTemplate enc
  split
  · exact (gate_fits N K 2 _ (gswGadget_length ..) _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  split
  · simp only [List.length_replicate]; exact (Nat.le_add_left (gswWidth N K) _).trans (Nat.le_add_right ..)
  split
  · exact (wire_fits _ _ _ _ _ _ _ _ [] (gswConstant_length ..) (Nat.zero_le _) _).trans (Nat.le_add_left ..)
  · simp

theorem gsw_template_upper (S : ℕ) :
    ∃ L : ℕ → ℕ, PolyCost L 16 ∧ ∀ n i,
      (gswTemplate S n (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)) i).length ≤ L n := by
  refine ⟨_, ?_, fun n i => gsw_fits S n _ _ i⟩
  have hn := ring_upper S
  have hk := width_upper S
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  unfold gswLimit gateLimit wireLimit operandWidth gswWidth rowWidth lenA
  apply PolyCost.weaken
  · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
  · decide

end BggLoaderCost
end AdvancedEncryption.RingBTVW.LayerProgram
