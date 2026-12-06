import PE.Impl.RingBTVW.FamilyRegisterFlow
import PE.Impl.RingBTVW.FamilyTemplateDegree
import PE.Impl.RingBTVW.FamilyStreamDegree

/-! Cost degrees of the literal register initializations on the real stream paths. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
open SigabaNeo.Lattices

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def tapeDegree (profile : List ℕ) (t : Fin 256) :=
  if h : 133 ≤ t.val ∧ t.val < 253 then gB profile ⟨t.val-133,by omega⟩ else 14

def WritesAt (L : List ℕ) (ops : ℕ → List (Fin 256 × ℕ)) : Prop :=
  ∃ C, ∀ n p, p ∈ ops n → p.2 ≤ wordCap C n (tapeDegree L p.1)

private theorem nil_writes (L : List ℕ) : WritesAt L (fun _ => []) :=
  ⟨0,fun _ _ h => False.elim (List.not_mem_nil h)⟩

private theorem cons_writes {L ops f} (t : Fin 256)
    (hf : PolyCost f (tapeDegree L t)) (h : WritesAt L ops) :
    WritesAt L (fun n => (t,f n)::ops n) := by
  obtain ⟨A,ha⟩ := hf
  obtain ⟨B,hb⟩ := h
  refine ⟨max A B,fun n p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hx
  · exact (ha n).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (hb n p hx).trans (Nat.mul_le_mul_right _ (le_max_right ..))


local macro "write_degree" : tactic => `(tactic| (
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact ringUpper
      | with_reducible exact widthUpper
      | with_reducible exact digitsUpper
      | with_reducible exact columnsUpper
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.mul
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.sub
  · decide +kernel))

attribute [local irreducible] PolyCost in
theorem top_writes {th b w p : ℕ → ℕ} (hh : PolyCost th 1)
    (hb : PolyCost b 22) (hw : PolyCost w 22) (hp : PolyCost p 22) :
    WritesAt topEntry (fun n => wordsTx (degree n) (modulusBits n) (digits n)
      (columns n) 512 (th n) (b n) (w n) (p n)) := by
  unfold wordsTx
  simp only [VT,lenA,nBI]
  repeat' (apply cons_writes; write_degree)
  exact nil_writes _

attribute [local irreducible] PolyCost in
theorem predicate_writes {p r x : ℕ → ℕ} (hp : PolyCost p 22) (hr : PolyCost r 22) (hx : PolyCost x 22) :
    WritesAt predicateEntry (fun n => wordsG (degree n) (modulusBits n) (digits n)
      (columns n) 512 (p n) (r n) (x n)) := by
  unfold wordsG
  simp only [VG,lenA,nPos]
  repeat' (apply cons_writes; write_degree)
  exact nil_writes _

end AdvancedEncryption.RingBTVW.Family.Register
