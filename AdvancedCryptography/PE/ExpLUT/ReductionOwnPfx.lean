import PE.ExpLUT.ReductionAssembleClosed

/-!
# The own part of the replacement, with prefixed variables

`handle C q` runs the own algorithm of a channel and `clear1` with their variables prefixed by `q`
(`Node.pfx`). In the reduction's circuit this runs as the unprefixed node in the environment read
through `q` (`run_ownPart`): every buffer the own code writes is one of the reduction's own buffers,
whose widths are constants (`widthFixed_rcircuit`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf

namespace Body

mutual
theorem writesIn_of_nOK (bk : String → Bool) : ∀ (n : Node) (ok : String → Bool),
    nOK ok bk n = true → n.writesIn bk = true
  | .call _ ps ins outs, ok, h => by
    simp only [nOK, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Node.writesIn, List.all_eq_true]
    intro r hr
    have := h.2 r hr
    simp only [rOK, Bool.and_eq_true] at this
    exact this.1.1
  | .seq ns, ok, h => by
    simp only [nOK] at h
    simp only [Node.writesIn]
    exact writesInAll_of_nOK bk ns ok h
  | .parallel _ _ b, ok, h | .loop _ _ b, ok, h => by
    simp only [nOK, Bool.and_eq_true] at h
    simp only [Node.writesIn]
    exact writesIn_of_nOK bk b _ h.2
  | .until _ _ _ b, ok, h => by
    simp only [nOK, Bool.and_eq_true] at h
    simp only [Node.writesIn]
    exact writesIn_of_nOK bk b _ h.2
  | .copy d _ _, ok, h | .select d _ _ _, ok, h => by
    simp only [nOK, rOK, Bool.and_eq_true] at h
    simp only [Node.writesIn]
    tauto
  | .gather d _ _, ok, h => by
    simp only [nOK, rOK, Bool.and_eq_true] at h
    simp only [Node.writesIn]
    tauto
  | .oracle .., _, h => by simp [nOK] at h
  | .invoke .., _, _ => rfl

theorem writesInAll_of_nOK (bk : String → Bool) : ∀ (ns : List Node) (ok : String → Bool),
    nOKAll ok bk ns = true → Node.writesInAll bk ns = true
  | [], _, _ => rfl
  | n :: ns, ok, h => by
    simp only [nOKAll, Bool.and_eq_true] at h
    simp only [Node.writesInAll, writesIn_of_nOK bk n ok h.1, writesInAll_of_nOK bk ns ok h.2,
      Bool.and_self]
end

theorem ownBuffers_width (C : Consts) : ∀ b ∈ ownBuffers C, ∃ w, b.width = .const w := by
  intro b hb
  simp only [ownBuffers, ownBufs, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with ⟨b0, -, rfl⟩ | h <;> [exact ⟨_, rfl⟩; (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩)]

/-- The buffers of the reduction's circuit with names fresh for `ap` have constant widths. -/
theorem widthFixed_rcircuit (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) :
    WidthFixed (rcircuit C A kA a) kA freshB := by
  intro x b hb hx e1 e2
  simp only [Implementation.buffer?, rcircuit, List.find?_append] at hb
  cases h : (ownBuffers C).find? (·.name == x) with
  | some b' =>
    rw [h, Option.some_or] at hb
    cases hb
    obtain ⟨w, hw⟩ := ownBuffers_width C _ (List.mem_of_find?_eq_some h)
    rw [hw]; rfl
  | none =>
    rw [h, Option.none_or] at hb
    have hm := List.find?_some hb
    obtain ⟨b0, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hb)
    simp only [Buffer.prefixed, beq_iff_eq] at hm
    subst hm
    simp only [freshB, decide_eq_true_eq] at hx
    exact absurd (by simp [String.toList_append]) hx

/-- **The own part of `handle`** runs as the unprefixed node in the environment read through the
prefix. -/
theorem run_ownPart {m : Type → Type} [Monad m] [LawfulMonad m] [Alternative m] (H : Handler m)
    (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (q : String) (i : ℕ)
    (env : String → ℕ) (s : Store) :
    Node.run (rcircuit C A kA a) kA H (Node.pfx q (.seq [ownNode C (chanAlg i), clear1 C])) env s =
      Node.run (rcircuit C A kA a) kA H (.seq [ownNode C (chanAlg i), clear1 C]) (penv q env) s := by
  refine Node.run_pfx q H (widthFixed_rcircuit C A kA a) _ env s ?_
  refine writesIn_of_nOK freshB _ (fun _ => false) ?_
  have := ownPart_ok C q i
  rwa [nOK_pfx] at this

end Body

end AdvancedCryptography.ExpLUT.Red

end
