import PE.RingBTVW.LayerRowSelection

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode Family Fresh PE.BranchingProgram
open RingBTVW.Prog PE.Generic

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "bitK" => (modulusBits m)
local notation "ringN" => (degree m)
local notation "k" => (digits m)
local notation "ds" => Fin (columns m)
local notation "cfg" => (config m (predicateBound S n))

private def attrCodec (l : ℕ) : FixedEnc (Growing.Attribute l) (8*l) :=
  ⟨Growing.encAttribute l,(Growing.encAttribute l).injective,Growing.attribute_length⟩

/-- Fixed-width scratch data kept by the sampler between key queries. Matrices
are serialized in row-major order, including the full ring entries of W. -/
noncomputable def witnessCodec :=
  let row := matEnc (N := ringN) (K := bitK) ds (Col k)
  let rm := FixedEnc.fun (α := Input n) row
  let w := FixedEnc.fun (α := Input n × Fin 2 × Col k × Fin k × Fin ringN) row
  let psi := FixedEnc.fun (α := Input n) (matEnc (N := ringN) (K := bitK) (Fin 2) (Col k))
  ((attrCodec n).prod ((matEnc (N := ringN) (K := bitK) (Fin 1) ds).prod (rm.prod (w.prod psi)))).comap
    (fun s : KeyWitness S t => (s.attributeBits,s.c₀,s.Rm,s.W,s.Ψ)) (by
      intro a b h
      exact congrArg (fun p => (⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩ : KeyWitness S t)) h)

private noncomputable abbrev pub := publicCodec n (digit_capacity m) cfg
private noncomputable abbrev ct := Encryption.ciphertextCodec (digit_capacity m) cfg n

/-- Public key first and ciphertext last: the two projections read these fields
directly from the same secret used for the simulated key answers. -/
noncomputable def selectedCodec :=
  (((pub S t).prod (witnessCodec S t)).prod (ct S t)).comap
    (fun s : (MPK (ringAt m n) ds (TrapCol k) × Ciphertext (ringAt m n) ds (TrapCol k)) × KeyWitness S t => ((s.1.1,s.2),s.1.2)) (by
      intro a b h
      exact congrArg (fun p => ((p.1.1,p.2),p.1.2)) h)

attribute [local irreducible] PolyCost

theorem witness_width : fixLen (witnessCodec S t) =
    8*n + (columns m*(ringN*bitK) +
    (n*8*(columns m*((2*k)*(ringN*bitK))) +
    ((n*8*(2*((2*k)*(k*ringN))))*(columns m*((2*k)*(ringN*bitK))) +
    n*8*(2*((2*k)*(ringN*bitK)))))) := by
  change 8*n + ((Enum.list (α := Fin 1)).length*((Enum.list (α := ds)).length*(ringN*bitK)) +
    ((Enum.list (α := Fin (n*8))).length*((Enum.list (α := ds)).length*((Enum.list (α := Col k)).length*(ringN*bitK))) +
    ((Enum.list (α := Fin (n*8) × Fin 2 × Col k × Fin k × Fin ringN)).length*
      ((Enum.list (α := ds)).length*((Enum.list (α := Col k)).length*(ringN*bitK))) +
      (Enum.list (α := Fin (n*8))).length*((Enum.list (α := Fin 2)).length*((Enum.list (α := Col k)).length*(ringN*bitK)))))) = _
  simp only [Enum.length_prod,Algo.len_fin,one_mul]

theorem witness_width_degree : PolyCost (fun t => fixLen (witnessCodec S t)) 23 := by
  simp only [witness_width]
  have hn := (ring_upper S).succIndex
  have hw := (width_upper S).succIndex
  have hd := (columns_upper S).succIndex
  have hk := (digits_upper S).succIndex
  have hindex : PolyCost (fun t : ℕ => t+1) 1 := PolyCost.index.succIndex
  apply PolyCost.weaken
  · with_reducible
      repeat' first | exact hn | exact hw | exact hd | exact hk | exact hindex | exact PolyCost.const _
                    | apply PolyCost.add | apply PolyCost.mul
  · decide

theorem selected_width_degree (hS : 0 < S) :
    PolyCost (fun t => fixLen (selectedCodec S t)) 23 := by
  let h := (joint_width_degree S hS).succIndex.add (witness_width_degree S)
  apply h.mono
  intro t
  exact (Nat.add_right_comm (fixLen (pub S t)) (fixLen (witnessCodec S t)) (fixLen (ct S t))).le

noncomputable abbrev selectedCodes (hS : 0 < S) := rowCodes («n» := n) hS (selectedCodec S t)

theorem selected_state_degree (hS : 0 < S) (j : Step) :
    PolyCost (fun t => stateBound (selectedCodes S t hS) (rowBits S (t+1) j)) 23 := by
  have rows : PolyCost (fun t => rowBits S (t+1) j) 17 := (row_state_degree S hS j).succIndex.mono
    (fun t => Nat.le_max_left (rowBits S (t+1) j) _)
  exact rows.max ((((PolyCost.const 1).add ((PolyCost.const 8).mul PolyCost.index.succIndex)).add
    (selected_width_degree S hS)).add (PolyCost.const 3))

noncomputable abbrev selectedPrefix := (pub S t).prod (witnessCodec S t)

noncomputable def selectedChallenge :=
  chalBodyP (fixLen (selectedPrefix S t)) (shiftOffset S n)

theorem selected_challenge_law (v) (μ : Bool) :
    (selectedChallenge S t).law (Tape.io2 (R := 5) ((selectedCodec S t).enc v) [μ] []) =
      PMF.pure (Tape.io2 (R := 5) (shiftedView S t μ v.1.2) [] []) := by
  have h := challenge_suffix_law S t ((selectedPrefix S t).enc (v.1.1,v.2)) v.1.2 μ
  rw [(selectedPrefix S t).length] at h
  exact h

theorem selected_public_law (v) :
    (readPublic (fixLen (pub S t))).law (Tape.io2 (R := 1) ((selectedCodec S t).enc v) [] []) =
      PMF.pure (Tape.io2 (R := 1) ((pub S t).enc v.1.1) [] []) := by
  have h := read_public_word ((pub S t).enc v.1.1) ((witnessCodec S t).enc v.2 ++ (ct S t).enc v.1.2)
  rw [(pub S t).length v.1.1,← List.append_assoc] at h
  exact h

/-- Projecting the public key scans the full selected state. Its tape bound has
degree 23 and the copied prefix has degree 17. -/
theorem selected_public_clock (hS : 0 < S) (j : Step) :
    PolyCost (fun t => (readPublic (fixLen (pub S t))).timeBoundT
      (Tape.io2 (R := 1) (stateBound (selectedCodes S t hS) (rowBits S (t+1) j)) 0 0)) 40 := by
  have wp : PolyCost (fun t => fixLen (pub S t)) 17 :=
    (joint_width_degree S hS).succIndex.mono fun _ => Nat.le_add_right ..
  let count := ((PolyCost.const 3).mul wp).add (PolyCost.const 3)
  exact (count.mul (((PolyCost.const 2).mul ((selected_state_degree S hS j).add count)).add
    (PolyCost.const 5))).mono fun t => (read_public_bounds _ _).2

theorem selected_post_cost (hS : 0 < S) (j : Step) :
    ∃ B : ℕ → ℕ, PolyCost B 46 ∧ ∀ t (A : Machine 3),
      (Post A.time (stateBound (selectedCodes S t hS) (rowBits S (t+1) j)) (8*(t+1)) 1).cost ≤
        B t*A.cost :=
  post_cost_of_capacity (by decide : 1 ≤ 23) (selected_state_degree S hS j)
    ((PolyCost.const 8).mul PolyCost.index.succIndex)

theorem selected_prefix_degree (hS : 0 < S) :
    PolyCost (fun t => fixLen (selectedPrefix S t)) 23 :=
  (selected_width_degree S hS).mono fun _ => Nat.le_add_right ..

theorem selected_challenge_size (hS : 0 < S) :
    PolyCost (fun t => (selectedChallenge S t).size) 1 :=
  chal_size_degree (selected_prefix_degree S hS) (field_degrees S hS).2.succIndex

theorem selected_challenge_clock (hS : 0 < S) (j : Step) :
    PolyCost (fun t => (selectedChallenge S t).timeBoundT
      (Tape.io2 (R := 5) (stateBound (selectedCodes S t hS) (rowBits S (t+1) j)) 1 0)) 46 :=
  chal_clock_degree (selected_prefix_degree S hS)
    ((field_degrees S hS).2.succIndex.weaken (by decide : 17 ≤ 23)) (selected_state_degree S hS j)

theorem selected_post_law (hS : 0 < S) (j : Step) (T : ℕ) (o : List Bool)
    (st : List Bool × GState (Growing.univ S hS n) _) (fits : o.length ≤ T)
    (inv : InvS (fun w => ∃ v, rowWord S n j v = w) (rowBits S n j) (fun _ => True) st) :
    (Post T (stateBound (selectedCodes S t hS) (rowBits S n j)) (8*n) 1).run
      (Inline.pairOut o ((selectedCodes S t hS).encState st)) = PMF.pure (postG (obs (o,st.2))) :=
  row_post_run hS (selectedCodec S t) _ _ o st fits
    (postOK_of_invS _ inv (length_encState_le inv))

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
