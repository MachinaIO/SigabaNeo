import PE.Impl.ExpLUT.Asymptotic.KeyCandidateCost
import PE.Impl.ExpLUT.Asymptotic.KeyTapeBudget

/-! Shared register and index bounds for the compiled public and correction rows. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

noncomputable def room (D : Dims) (external : ℕ) :=
  let I := tableBound D
  let R := D.N * D.K
  let W := (setting D).E.W
  let H := (Enum.list (α := Jh D)).length
  external + 1 + I + 2*D.N + I*R + 2*(I*R) + (2*D.K)*R + D.K*R + D.K*R +
    H*(D.K*R + D.K*R) + W + W*R + W*(D.K*R) + codecSize (mpkEnc D) + R +
    targetTailLength D

@[fun_prop] theorem polynomial_room {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    PolynomiallyBounded (fun n => room (dims n) (x n)) := by
  have hN := polynomial_degree
  have hK := polynomial_modulusBits
  have hi := table_poly
  have hmpk : PolynomiallyBounded (fun n => codecSize (mpkEnc (dims n))) :=
    .mono_of_le (KeyEval.polynomial_budget (PolynomiallyBounded.const 0)) fun n => (KeyEval.budget_bounds (dims n) 0).2.1
  have width n : (setting (dims n)).E.W = 2^22 := rfl
  have hH : PolynomiallyBounded (fun n => (Enum.list (α := Jh (dims n))).length) := by
    simp_rw [fun D => (public_input_lengths D).2.2.2.2]
    exact PolynomiallyBounded.const (22*2)
  simp only [room,targetTailLength,width]
  key_poly

/-- All capacities here concern logical words or registers, so they also apply after lifting the input layout. -/
structure Room (D : Dims) (M I : ℕ) : Prop where
  sizes : TrySizeInputs D I
  indices : I ≤ M
  offsets : I * (D.N*D.K) ≤ M
  exponent : 2*D.N ≤ M
  positive : 2*(I*(D.N*D.K))+(2*D.K)*(D.N*D.K) ≤ M
  negative : D.K*(D.N*D.K)+D.K*(D.N*D.K) ≤ M
  helpers : (Enum.list (α := Jh D)).length*(D.K*(D.N*D.K)+D.K*(D.N*D.K)) ≤ M
  width : (setting D).E.W ≤ M
  publicRows : (setting D).E.W*(D.N*D.K) ≤ M
  source : I*(D.N*D.K)+(setting D).E.W*(D.K*(D.N*D.K)) ≤ M
  mpk : codecSize (mpkEnc D) ≤ M
  target : D.N*D.K + targetTailLength D ≤ M

theorem room_spec (D : Dims) (external : ℕ) : Room D (room D external) (tableBound D) := by
  constructor
  · exact tableBounds D
  all_goals dsimp only [room]; omega

noncomputable def assembleResult (D : Dims) (M : ℕ) (b : Fin 64 → ℕ) :=
  let L := (assemblyIndices D).length * (D.N*D.K)
  Function.update (Function.update (gatherBase M (assemblyReady b)) 4 L) 19 L

def assembleTime (D : Dims) (M I : ℕ) :=
  (2*M+5) + (appendAllowance M + (gatherTime M D.N D.K I I + (2*M+5)))

theorem assemble {D : Dims} {M I : ℕ} (ctx : Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hb : b rB1 = 1)
    (hz : b rZ ≤ D.N*D.K) (hs : b 18 + b 17 ≤ M) :
    let c := assembleResult D M b
    Cert (MVM.compile (assembleC D)) (layout M D.N D.K b) (layout M D.N D.K c) (assembleTime D M I) ∧
    RingInputs M D.N D.K (layout M D.N D.K c) := by
  have hl := (assemblyIndices_length D).le.trans ctx.sizes.output
  have hlen := (Nat.mul_le_mul_right (D.N*D.K) hl).trans ctx.offsets
  let c := Function.update b 0 (b 18)
  have hc := h.update_layout 0 (b 18) (by simpa using h.top (tR 18))
  have p0 := layout_copy_update M D.N D.K b h.top 0 18
  have p1 := layout_append_uniform M D.N D.K c hc.top 0 17 (by simpa [c] using hs)
  have he : Function.update c 0 (c 0 + c 17) = assemblyReady b := by simp [c, assemblyReady]
  rw [he] at p1
  have ha := h.update_layout 0 _ hs
  have p2 := compile_gatherC M D.N D.K I (assemblyIndices D) (assemblyReady b) ha hb hz ctx.offsets
    (assemblyIndices_bound D I ctx.sizes.assembly) hlen
  have hg := (gatherBase_inputs _ _ _ _ ha).update_layout 4 _ hlen
  have p3 := layout_copy_update M D.N D.K _ hg.top 19 4
  simp only [Function.update_self] at p3
  refine ⟨?_,hg.update_layout 19 _ hlen⟩
  rw [assembleC_eq]
  apply (p0.seq (p1.seq (p2.seq p3))).mono le_rfl le_rfl
  unfold assembleTime gatherTime
  gcongr

@[fun_prop] theorem polynomial_assembleTime {M I : ℕ → ℕ} (hm : PolynomiallyBounded M)
    (hi : PolynomiallyBounded I) : PolynomiallyBounded (fun n => assembleTime (dims n) (M n) (I n)) := by
  simp only [assembleTime,gatherTime,gatherStepTime,fetchTime,appendAllowance,moveAllowance]
  fun_prop

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate
