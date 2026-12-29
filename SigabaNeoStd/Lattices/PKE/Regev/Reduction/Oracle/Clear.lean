import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Base

/-!
# The replaced oracle nodes: zeroing the scratch buffers

`run_clear`: the node `Red.clear` zeroes every scratch buffer of the reduction's own store
(`zeroS`), from any contents of the right lengths.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit

variable (C : Consts)

/-- The own contents with every scratch buffer zero. -/
def zeroS (F : String → List ℕ) (b : String) : List ℕ :=
  if b ∈ (scratch C).map (·.name) then List.replicate (ownL C b) 0 else F b

/-- The lengths of the scratch buffers. -/
def ScratchLen (F : String → List ℕ) : Prop :=
  ∀ b ∈ scratch C, (F b.name).length = b.length.eval 0 fun _ => 0

theorem run_clear (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ)
    (s : Store) (env : String → ℕ) (hZ : F "r.Z" = List.replicate C.Z 0)
    (hlen : ScratchLen C F) :
    Node.run (rcircuit C A kA a) kA HB (clear C) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (zeroS C F) ++ s.prefixed ap) := by
  simp only [ScratchLen, scratch, cbuf, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Size.eval] at hlen
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hlen
  have hZL : C.L ≤ C.Z := by simp [Consts.Z]; omega
  have hZA : C.Lans ≤ C.Z := by simp [Consts.Z]; omega
  have hZV : C.V ≤ C.Z := by simp [Consts.Z, Consts.Lans]; omega
  have hZm : C.m ≤ C.Z := by simp [Consts.Z]; omega
  have hZn : C.n ≤ C.Z := by simp [Consts.Z]; omega
  have hZ1 : 1 ≤ C.Z := by simp [Consts.Z]
  simp [clear, scratch, cbuf, Node.run, fr, readRef_Eg, ownNames, ownBuffers, cbuf, Index.eval,
    Size.eval, writeRef_rg, ownW, hZ, Function.update_apply, tail_of_length_one,
    List.drop_eq_nil_of_le, *]
  congr 2

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof
