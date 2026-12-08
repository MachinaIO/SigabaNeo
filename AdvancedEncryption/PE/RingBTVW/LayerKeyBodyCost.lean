import PE.RingBTVW.LayerPublicMatrixCost
import PE.RingBTVW.LayerKeyProposal

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape Family

attribute [local irreducible] PolyCost LeadingDegree
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

/-- Clock and exit space of the whole KeyGen body on the physical 257-tape layout. -/
theorem keyBody_bounds (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 257 → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let body n := keyBody S n (digit_capacity (m n)) (config (m n) (predicateBound S n)) (tryConfig (m n))
    LeadingDegree (fun n => (body n).timeBoundT (l n)) 48 ∧
      PolyCost (fun n => supB ((body n).lenBoundT (l n))) 17 := by
  intro m body
  let a n := XProg.frame keyMatrixPorts (PublicMatrixCost.matrix S n)
  let sample n := sampleProgram (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))) (tryConfig (m n))
  let b n := XProg.frame keySamplePorts (sample n)
  let la n := (a n).lenBoundT (l n)
  let lb n := (b n).lenBoundT (la n)
  have project {k} (e : Fin k ↪ Fin 257) (v : ℕ → Fin 257 → ℕ)
      (h : PolyCost (fun n => supB (v n)) 17) : PolyCost (fun n => supB (v n ∘ e)) 17 :=
    h.mono fun n => Finset.sup_le fun j _ => le_supB _ (e j)
  obtain ⟨ma,ms⟩ := PublicMatrixCost.matrix_bounds S _ (project keyMatrixPorts l space)
  have sa : PolyCost (fun n => supB (la n)) 17 := PublicMatrixCost.after_frame _ _ _ space ms
  have si := project keySamplePorts la sa
  have bt := sample_clock_of_input S hS _ si
  have bs := sample_space_of_input S hS _ si
  have sb : PolyCost (fun n => supB (lb n)) 17 := PublicMatrixCost.after_frame _ sample _ sa bs
  have finishBound n := keyFinish_bounds (supB (lb n)) (lb n) (le_supB _)
  have ft := ((PolyCost.const 1000).mul ((sb.add (PolyCost.const 1)).pow 2)).mono
    (fun n => (finishBound n).1)
  have fs : PolyCost (fun n => supB (keyFinish.lenBoundT (lb n))) 17 := (((PolyCost.const 3).mul sb).add (PolyCost.const 1)).mono
    (fun n => Finset.sup_le fun j _ => (finishBound n).2 j)
  refine ⟨?_, fs⟩
  have tail := (LeadingDegree.of_polyCost (bt.add ft)).weaken (show 36 ≤ 48 by decide)
  exact ma.add tail

end AdvancedEncryption.RingBTVW.LayerProgram
