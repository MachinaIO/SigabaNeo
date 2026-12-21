import SigabaNeoStd.Examples.RegevPKE.Submission
import SigabaNeoStd.Machines.ClockDegree

/-!
# The costs of the declared machines

The fixed-width templates are part of the transition table. The compiler
charges the size of each program times the eighth power of its workspace.
The pre-query request includes a unary answer limit, so its size alone is
at least the matrix length. These facts also give matching lower bounds on
the declared clocks without adding a padding term.
-/

namespace SigabaNeo.Examples.RegevPKE
open SigabaNeo.Tape SigabaNeo.Tape.Prog Code
open scoped LeadingDegree

theorem degree_width : LeadingDegree width 0 := by
  unfold width
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_dim : LeadingDegree dim 3 := by
  unfold dim
  exact (LeadingDegree.index.add (.const 1)).pow 3

theorem degree_rows : LeadingDegree rows 3 := by
  have hd := degree_dim
  have hw := degree_width
  unfold rows
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_matrix : LeadingDegree matrixBits 6 := by
  have hd := degree_dim
  have hw := degree_width
  have hr := degree_rows
  unfold matrixBits
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem matrix_lower (κ : ℕ) : κ^6 ≤ matrixBits κ := by
  have hK := width_ge κ
  have h : κ^3 ≤ dim κ := Nat.pow_le_pow_left (Nat.le_succ κ) 3
  have hm : dim κ ≤ rows κ := by
    have := Nat.le_mul_of_pos_right (dim κ+1) (show 0 < width κ by omega)
    unfold rows
    omega
  rw [show 6 = 3+3 by decide, pow_add]
  exact (Nat.mul_le_mul (h.trans hm) h).trans (Nat.le_mul_of_pos_right _ (by omega))

private theorem request_lower (κ : ℕ) : κ^6 ≤ (request κ (matrixBits κ)).size := by
  have h := matrix_lower κ
  rw [request, size_seq, size_seq, size_writeTail, List.length_replicate]
  omega

private theorem degree_request : LeadingDegree (fun κ ↦ (request κ (matrixBits κ)).size) 6 := by
  have := degree_matrix
  simp only [request, writeFixed, size_iter, size_seq, size_prim, Prim.pad, size_writeTail,
    List.length_replicate]
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_key_pre : LeadingDegree (fun κ ↦ (keyPlan κ).before.size) 6 := by
  have := degree_request
  simp only [keyPlan, keyPre, drawMany, drawWord, size_iter, size_seq, size_prim,
    size_ifBit, size_coin, size_writeTail, Prim.pad, List.length_cons, List.length_nil]
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_enc_pre : LeadingDegree (fun κ ↦ (encPlan κ).before.size) 6 := by
  have := degree_request
  simp only [encPlan, encPre, readFixed, size_dropN, size_iter, size_seq, size_prim,
    size_ifBit, Prim.pad]
  apply LeadingDegree.weaken
  · leading_degree
  · decide

private theorem degree_noise : LeadingDegree noise 1 := by
  unfold noise
  apply LeadingDegree.weaken
  · leading_degree
  · decide

set_option maxHeartbeats 450000 in
theorem degree_key_post : LeadingDegree (fun κ ↦ (keyPlan κ).after.size) 6 := by
  have hd := degree_dim
  have hw := degree_width
  have hr := degree_rows
  have he := degree_noise
  simp only [keyPlan, keyPost, sampleError, keyOutput, drawMany, drawWord, bitWord, writeFixed,
    size_iter, size_seq, size_ifBit, size_prim, size_coin, Prim.pad, size_writeTail,
    List.length_cons, List.length_nil, word_length, size_putW, vector_length, size_mulP,
    size_zipP, size_appendP]
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_enc_post : LeadingDegree (fun κ ↦ (encPlan κ).after.size) 6 := by
  have hd := degree_dim
  have hw := degree_width
  have hr := degree_rows
  simp only [encPlan, encPost, readFixed, writeFixed, size_encryptP, size_iter, size_seq,
    size_ifBit, size_prim, Prim.pad]
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_dec : LeadingDegree (fun κ ↦ (decCode κ).size) 3 := by
  have hd := degree_dim
  have hw := degree_width
  simp only [decCode, decP, unpack, recover, size_seq, size_dropN, size_mulP, size_zipP,
    size_putW, word_length, readFixed, writeFixed, size_iter, size_ifBit, size_prim, Prim.pad]
  have hsub : LeadingDegree (fun κ ↦ width κ - 1) 0 := hw.mono fun _ ↦ Nat.sub_le ..
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem degree_dec_bound : LeadingDegree decBound 3 := by
  have hd := degree_dim
  have hw := degree_width
  unfold decBound
  apply LeadingDegree.weaken
  · leading_degree
  · decide

theorem query_price (κ : ℕ) (q : Fin 2 × List Bool) : oracle.queryCost κ q = κ + q.2.length := by
  rcases q with ⟨i,w⟩
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
private theorem tight_query (p : ℕ → SingleQuery 84 2) (valid : ∀ κ, (p κ).Valid)
    (hw : ∀ κ, (p κ).width = κ) (hl : ∀ κ, (p κ).limit = matrixBits κ)
    (hd : ∀ κ, (p κ).depth = 7) (ho : ∀ κ, (p κ).op = 0) (hp : ∀ κ, (p κ).ports = ports)
    (cap : LeadingDegree (fun κ ↦ (p κ).cap) 6)
    (pre : LeadingDegree (fun κ ↦ (p κ).before.size) 6)
    (post : LeadingDegree (fun κ ↦ (p κ).after.size) 6)
    (lower : ∀ κ, κ^6 ≤ (p κ).before.size) :
    TightCost (fun κ ↦ (p κ).machine.costWith (oracle.queryCost κ))
      (.polynomial 54 (by decide)) := by
  apply Machine.tightCost_of_clock (a := 6) (d := 54) (k := 84)
    (fun κ ↦ (p κ).machine) oracle.queryCost (by decide) (by decide) (fun _ ↦ rfl)
  · simp only [SingleQuery.states, ho, hp]
    apply LeadingDegree.weaken
    · leading_degree
    · decide
  · change LeadingDegree (fun κ ↦ (p κ).clock) 54
    have hm := degree_matrix
    simp only [SingleQuery.clock, SingleQuery.frontTime, SingleQuery.queryTime,
      SingleQuery.backTime, SingleQuery.space, hw, hl, hd]
    apply LeadingDegree.weaken
    · leading_degree
    · decide
  · apply (LeadingDegree.index.add .index).weaken (by decide : max 1 1 ≤ 54) |>.mono
    intro κ
    apply SingleQuery.oracleCost _ (valid κ)
    intro w h
    rw [hw] at h
    rw [query_price]
    exact Nat.add_le_add_left h _
  · intro κ
    change κ^54 ≤ (p κ).clock
    have big : κ^6 ≤ 2*(p κ).space + 5 := by
      have := lower κ
      unfold SingleQuery.space
      omega
    have le := Nat.mul_le_mul (lower κ) (Nat.pow_le_pow_left big 8)
    rw [← pow_mul, ← pow_add] at le
    unfold SingleQuery.clock SingleQuery.frontTime
    rw [hd]
    exact le.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..))

theorem tight_key : TightCost (fun κ ↦ (keyPlan κ).machine.costWith (oracle.queryCost κ))
    (.polynomial 54 (by decide)) := by
  refine tight_query keyPlan valid_key (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ degree_key_pre degree_key_post ?_
  · exact (((LeadingDegree.const 2).mul .index).add (.const 1)).weaken (by decide)
  · intro κ
    exact (request_lower κ).trans (Nat.le_add_left ..)

theorem tight_enc : TightCost (fun κ ↦ (encPlan κ).machine.costWith (oracle.queryCost κ))
    (.polynomial 54 (by decide)) := by
  refine tight_query encPlan valid_enc (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ degree_enc_pre degree_enc_post ?_
  · have hr := degree_rows
    have hw := degree_width
    change LeadingDegree encBound _
    unfold encBound
    apply LeadingDegree.weaken
    · leading_degree
    · decide
  · intro κ
    exact (request_lower κ).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))

set_option maxHeartbeats 600000 in
theorem tight_dec : TightCost (fun κ ↦ ((decoder κ).liftOps 2).costWith (oracle.queryCost κ))
    (.polynomial 27 (by decide)) := by
  apply Machine.tightCost_of_clock (a := 3) (d := 27) (k := 84)
    (fun κ ↦ (decoder κ).liftOps 2) oracle.queryCost (by decide) (by decide) (fun _ ↦ rfl)
  · have st (κ : ℕ) : ((decoder κ).liftOps 2).states = (decCode κ).size+4 := by
      change ((XProg.prog (decCode κ)).toMachineT 4 6 0).states = _
      rw [XProg.states_toMachineT, XProg.card_state, XProg.size_prog]
    simp only [st]
    have hs := degree_dec
    apply LeadingDegree.weaken
    · leading_degree
    · decide
  · have hs := degree_dec
    have hb := degree_dec_bound
    change LeadingDegree decClock 27
    unfold decClock
    apply LeadingDegree.weaken
    · leading_degree
    · decide
  · apply ((LeadingDegree.const 0).weaken (show 0 ≤ 27 by decide)).mono
    intro κ
    exact le_of_eq (Machine.oracleCost_liftOps (decoder κ) 2 (oracle.queryCost κ))
  · intro κ
    have hK := width_ge κ
    have hd : κ^3 ≤ dim κ * width κ :=
      (Nat.pow_le_pow_left (Nat.le_succ κ) _).trans (Nat.le_mul_of_pos_right _ (by omega))
    have sz : κ^3 ≤ (decCode κ).size := by
      simp only [decCode, decP, unpack, size_seq, readFixed, size_iter, size_ifBit,
        size_prim, Prim.pad]
      omega
    have ht : κ^3 ≤ 2*(decBound κ+(decCode κ).size)+5 := by omega
    have h := Nat.mul_le_mul sz (Nat.pow_le_pow_left ht 8)
    rw [← pow_mul, ← pow_add] at h
    change κ^27 ≤ decClock κ
    exact h.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem costs (a : PublicKeyEncryption.Alg) :
    CostRate.Matches (Regev.algCost a) (Regev.cost a) := by
  cases a
  · exact tight_key
  · exact tight_enc
  · exact tight_dec

end SigabaNeo.Examples.RegevPKE
