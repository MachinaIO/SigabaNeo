import PE.ExpLUT.Practical.CircuitUniformBinding

/-! The test body sees exactly the same constant patch as the final body.
Its writes preserve the input and coin regions. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FinitePE
open ExpLUTSaved.EncNet (Frame padded)
open ExpLUTSaved.Uniform.Batch (Mem Bin Kernel Initial exec Ref Test Correct)
variable {α β : Type} {m n u v r : ℕ}

open Batch (Flags Tests)
variable {w : Pins α v} {f : α → Flags m}
def Network (w : Pins α v) (m n u : ℕ) (f : α → Flags m) :=
  Σ D, Plan (init m n w) D u ×' ∀ i : Fin m, Known D (fun t => f t.1 t.2.2.val t.2.1.val i)

@[macro_inline] def Network.test (p : Network w m n u f) : Test m n :=
  let r := width m n v+u
  ⟨code r p.2.1,fun i => Ref.of ((p.2.2 i).src.decode r)⟩

theorem Network.ok (p : Network w m n u f) (d : α) :
    Tests (setTest (bits w d) p.test) (f d) := by
  let r := width m n v+u
  refine ⟨?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨⟨b,j⟩,e,rfl⟩ := List.mem_map.mp h
      have q := List.mem_iff_getElem.mp e
      obtain ⟨i,k,l⟩ := q
      simp only [List.getElem_zipIdx,Prod.mk.injEq] at l
      change _ ≤ j
      omega
    · simp only [Network.test,code,List.mem_map] at h
      obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := h
      have e := List.mem_map_of_mem (f := Instr.dst) hi
      rw [p.2.1.fresh,List.mem_range'] at e
      obtain ⟨j,_,e⟩ := e
      change m+n+1 ≤ min i.dst (m+n+1+v+u)
      change i.dst = m+n+1+v+1*j at e
      omega
  intro a b s l h i
  have le : p.1.len ≤ r := by
    rw [p.2.1.exactLen]
    exact Nat.add_le_add_left p.2.1.bound _
  rw [setTest,Batch.exec_append]
  exact read_code (m := m) (n := n) (d,⟨b,l⟩,⟨a⟩) h p.2.1 le (p.2.2 i)

end ExpLUTSaved.Uniform.Param
