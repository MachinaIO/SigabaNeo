import PE.Impl.ExpLUT.Asymptotic.EncLayout
import SigabaNeoStd.Machines.Prog.FamilyCost
/-! Polynomial sizes of the ExpLUT encryption records, coins, and initializer. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape
open Prog Prog.EncW Prog.EncConf
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
private theorem dN : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
private theorem dK : PolyCost (fun n => (dims n).K) 1 := ⟨65536,fun n => by simp [dims,modulusBits]⟩
private theorem dM : PolyCost (fun n => (dims n).mb) 3 := by
  change PolyCost (fun n => 3*((dims n).N*(dims n).K)+408*(n+1)) 3
  have h : PolyCost (fun n : ℕ => n+1) 1 := ⟨1,by simp⟩
  exact ((PolyCost.const 3).mul (dN.mul dK)).add ((PolyCost.const 408).mul h)
attribute [local irreducible] PolyCost
local macro "layout_degree" : tactic => `(tactic| (
  have hb : ∀ n, (dims n).b = 22 := fun _ => rfl
  simp only [fixedSize, BCol, Wb, Jh, Col, Dig, Pos, Enum.length_prod, Prog.len_sum, Prog.len_fin, hb]
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact dN
      | with_reducible exact dK
      | with_reducible exact dM
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.mul
      | with_reducible apply PolyCost.pow
  · decide))
theorem public_key_length_degree : PolyCost (fun n => fixedSize (mpkEnc (dims n))) 6 := by layout_degree
theorem ciphertext_length_degree : PolyCost (fun n => fixedSize (ctEnc (dims n))) 6 := by layout_degree
theorem coin_length_degree : PolyCost (fun n => coinLength (dims n)) 6 := by
  unfold coinLength
  layout_degree
private theorem initPub : PolyCost (fun n => (((publicInitOps (dims n)).map InitOp.cost).sum)) 6 := by
  simp only [publicInitOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, InitOp.cost]
  layout_degree
private theorem initCoins : PolyCost (fun n => (((coinInitOps (dims n)).map InitOp.cost).sum)) 6 := by
  simp only [coinInitOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, InitOp.cost]
  layout_degree
private theorem initTpl : PolyCost (fun n => (((templateInitOps (dims n)).map InitOp.cost).sum)) 6 := by
  have hct := ciphertext_length_degree
  have hr : PolyCost (fun n => rotationSum (dims n)) 2 :=
    ((PolyCost.const 16).mul dN).mono (fun n => rotationSum_le (dims n))
  have hg : PolyCost (fun n => gD (dims n)) 2 := by
    unfold gD Lattices.gGen
    exact (PolyCost.const 1).add (((PolyCost.const 2).mul dN).mono fun _ => Nat.div_le_self ..)
  have hk : PolyCost (fun n => (dims n).K - 1) 1 := dK.mono fun _ => Nat.sub_le ..
  simp only [cost_templates_formula]
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact dN
      | with_reducible exact dK
      | with_reducible exact dM
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.mul
  · decide

theorem initializer_length_degree : PolyCost (fun n => ((encInitOps (dims n)).map InitOp.cost).sum) 6 := by
  simp only [encInitOps, List.map_append, List.sum_append]
  exact (initPub.add initCoins).add initTpl

theorem small_count_degree : PolyCost (fun n => nEncSmall (dims n) * (dims n).N) 5 := by
  unfold nEncSmall
  layout_degree

theorem flood_count_degree : PolyCost (fun n => nFl (dims n) * (dims n).N) 5 := by
  unfold nFl
  layout_degree

end AdvancedEncryption.ExpLUT.Asymptotic
