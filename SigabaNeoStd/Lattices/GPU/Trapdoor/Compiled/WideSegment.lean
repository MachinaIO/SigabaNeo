import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeedRun

/-!
# Symbolic arithmetic segments with a register frame
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Roots

/-- Check the arithmetic between two absolute instruction positions. The
register set includes the inputs as well as every temporary of the segment. -/
def Segment (C : List PInstr) (uses : ℕ → Bool) (i j : ℕ) (A B : SymRegs) : Prop :=
  let is := (C.drop i).take (j-i)
  i + is.length = j ∧
    match Roots.exec is A with
    | some out => Live out B ∧ out.all (fun x => uses x.1) = true
    | none => False

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}
  {C : List PInstr} {i j k r : ℕ} {uses : ℕ → Bool} {A B ρ : SymRegs}

theorem append_live {σ : SymRegs} (h : Live σ B) (ok : σ.all (fun x => uses x.1) = true)
    (keep : ∀ x ∈ ρ, uses x.1 = false) :
    ∀ r v, look (B ++ ρ) r = some v → look (σ ++ ρ) r = some v := by
  intro r v hv
  rw [look_append] at hv ⊢
  cases ho : look B r with
  | some x =>
    rw [ho] at hv
    cases hv
    rw [h.sub _ _ ho]
    rfl
  | none =>
    rw [ho] at hv
    have stale : uses r = false := keep (r,v) (look_mem (show look ρ r = some v from hv))
    cases hw : look σ r with
    | none => exact hv
    | some y =>
      have e : uses r = true := List.all_eq_true.mp ok _ (look_mem hw)
      rw [e] at stale
      cases stale

theorem Segment.run (check : Segment C uses i j A B)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (keep : ∀ x ∈ ρ, uses x.1 = false) (h : Abs s i (A ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z j (B ++ ρ) := by
  obtain ⟨len,check⟩ := check
  split at check
  · rename_i σ he
    obtain ⟨z,l,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw h (fun m hm => by
      rw [List.getElem_take, List.getElem_drop]
      exact List.getElem?_eq_getElem _) (exec_append he)
    rw [len] at hz
    exact ⟨z,l,hz.sub (append_live check.1 check.2 keep)⟩
  · exact check.elim

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
