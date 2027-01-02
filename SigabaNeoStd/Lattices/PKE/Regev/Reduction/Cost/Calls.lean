import SigabaNeoStd.Lattices.PKE.Regev.Reduction.State
import SigabaNeoStd.Circuit.OracleXf.CostBase
import SigabaNeoStd.Circuit.Ports.Cost

/-!
# The cost of the reduction: one call

The exact work of one `call` node of the reduction's own code. The steps of an implementation are
bounded through its `tight` field (`Ports.steps_le`) and its declared `cost` expression, never
through the values of its `steps` or `size` fields. The cost expressions enter the proof only
through one requirement per operation, `Ports.OpBound op b` (`Ports.ob_oConst`, ...): the cost is at
most `K · (1 + b ps) ^ 8` for the budget `b` of the operation. When an implementation changes, only
its `ob_` lemma has to be proved again.

## The requirement on the cost expressions

At every call site of the reduction, a parameter is one of two kinds:

* *bounded*: a constant of the reduction (`C.L`, `C.W`, `C.V`, `C.m`, `C.n`, `C.K`, `C.Q`, `κ`,
  ...) or the loop variable of a table scan (below `C.Q`). All of them are at most `M`, which is
  polynomial in `κ` and linear in the adversary's cost.
* *paid* parameters describe an input or oracle region of count `c` and width `w`.
  The program pays for `c · w` input bits or oracle glue. The product is bounded by `M`.
  Neither factor alone is bounded when the other is zero.

| Operation | Parameters (kind) | Budget `b` |
|---|---|---|
| `Const` `Lt` `EqW` `KeyEq` `And` `Or` `AndNot` `Mux` `Inc` `Uniform` `DecodeLR` `TMatVec` `MaskDot` `Unpack` `ParseSample` | all bounded | sum of the parameters |
| `QueryRead` | `c w` paid, `h v` paid (or `0 0`), `L W` bounded | `c·w + h·v + L + W` |
| `PortWrite` | `c w` paid, `L W` bounded | `c·w + L + W` |
| `LenRegion` | `c w` paid, `W` bounded | `c·w + W` |

`OpBound op b` asks for a constant `K` with `cost ≤ K · (1 + b ps) ^ 8` for all parameters. So a
cost may be any polynomial of degree at most `8` in its budget. A term that mentions a paid `c` or
`w` must be bounded by a polynomial in the product `c · w` (and bounded parameters). Bare `c`,
bare `w`, `clog2 c` and `clog2 w` are not, because the other factor may be `0`.

* `Red.Cs`: one constant above the constants of every operation of the reduction.
* `Ports.wk_const`, ...: a call whose budget is at most `6 M` costs at most `Cs * (16 * (M + 1) ^ 8)`.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

theorem ob_oLt : OpBound oLt List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oEqW : OpBound oEqW List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oKeyEq : OpBound oKeyEq List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oAnd : OpBound oAnd List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oOr : OpBound oOr List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oMux : OpBound oMux List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oInc : OpBound oInc List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oUnif : OpBound oUnif List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oDec : OpBound oDec List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oTMV : OpBound oTMV List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oMD : OpBound oMD List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oUnpack : OpBound oUnpack List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oParse : OpBound oParse List.sum := ob_poly _ (by decide) (by decide)
/-- The constants of the operations, as opaque atoms. -/
@[irreducible] noncomputable def kLt : ℕ := Cd oLt ob_oLt
@[irreducible] noncomputable def kEqW : ℕ := Cd oEqW ob_oEqW
@[irreducible] noncomputable def kKeyEq : ℕ := Cd oKeyEq ob_oKeyEq
@[irreducible] noncomputable def kAnd : ℕ := Cd oAnd ob_oAnd
@[irreducible] noncomputable def kOr : ℕ := Cd oOr ob_oOr
@[irreducible] noncomputable def kMux : ℕ := Cd oMux ob_oMux
@[irreducible] noncomputable def kInc : ℕ := Cd oInc ob_oInc
@[irreducible] noncomputable def kUnif : ℕ := Cd oUnif ob_oUnif
@[irreducible] noncomputable def kDec : ℕ := Cd oDec ob_oDec
@[irreducible] noncomputable def kTMV : ℕ := Cd oTMV ob_oTMV
@[irreducible] noncomputable def kMD : ℕ := Cd oMD ob_oMD
@[irreducible] noncomputable def kUnpack : ℕ := Cd oUnpack ob_oUnpack
@[irreducible] noncomputable def kParse : ℕ := Cd oParse ob_oParse
theorem exists_Cs : ∃ c : ℕ, 1 ≤ c ∧ kConst + 1 ≤ c ∧ kLt + 1 ≤ c ∧ kEqW + 1 ≤ c ∧ kKeyEq + 1 ≤ c ∧ kAnd + 1 ≤ c ∧ kOr + 1 ≤ c ∧ kAndNot + 1 ≤ c ∧ kMux + 1 ≤ c ∧ kInc + 1 ≤ c ∧ kUnif + 1 ≤ c ∧ kDec + 1 ≤ c ∧ kTMV + 1 ≤ c ∧ kMD + 1 ≤ c ∧ kUnpack + 1 ≤ c ∧ kParse + 1 ≤ c ∧ kLR + 1 ≤ c ∧ kQR + 1 ≤ c ∧ kPW + 1 ≤ c := by
  refine ⟨kConst + kLt + kEqW + kKeyEq + kAnd + kOr + kAndNot + kMux + kInc + kUnif + kDec + kTMV + kMD + kUnpack + kParse + kLR + kQR + kPW + 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A constant above `Cd op + 1` for every operation. It is chosen, never unfolded: unfolding the
constants of the operations is expensive. -/
noncomputable def Cs : ℕ := Classical.choose exists_Cs

theorem one_le_Cs : 1 ≤ Cs := (Classical.choose_spec exists_Cs).1

theorem hc_Const : Cd oConst ob_oConst + 1 ≤ Cs := by
  rw [show Cd oConst ob_oConst = kConst by unfold kConst; rfl]
  exact (Classical.choose_spec exists_Cs).2.1
theorem hc_Lt : Cd oLt ob_oLt + 1 ≤ Cs := by
  rw [show Cd oLt ob_oLt = kLt by unfold kLt; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.1
theorem hc_EqW : Cd oEqW ob_oEqW + 1 ≤ Cs := by
  rw [show Cd oEqW ob_oEqW = kEqW by unfold kEqW; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.1
theorem hc_KeyEq : Cd oKeyEq ob_oKeyEq + 1 ≤ Cs := by
  rw [show Cd oKeyEq ob_oKeyEq = kKeyEq by unfold kKeyEq; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.1
theorem hc_And : Cd oAnd ob_oAnd + 1 ≤ Cs := by
  rw [show Cd oAnd ob_oAnd = kAnd by unfold kAnd; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.1
theorem hc_Or : Cd oOr ob_oOr + 1 ≤ Cs := by
  rw [show Cd oOr ob_oOr = kOr by unfold kOr; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.1
theorem hc_AndNot : Cd oAndNot ob_oAndNot + 1 ≤ Cs := by
  rw [show Cd oAndNot ob_oAndNot = kAndNot by unfold kAndNot; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.1
theorem hc_Mux : Cd oMux ob_oMux + 1 ≤ Cs := by
  rw [show Cd oMux ob_oMux = kMux by unfold kMux; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.1
theorem hc_Inc : Cd oInc ob_oInc + 1 ≤ Cs := by
  rw [show Cd oInc ob_oInc = kInc by unfold kInc; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.1
theorem hc_Unif : Cd oUnif ob_oUnif + 1 ≤ Cs := by
  rw [show Cd oUnif ob_oUnif = kUnif by unfold kUnif; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.1
theorem hc_Dec : Cd oDec ob_oDec + 1 ≤ Cs := by
  rw [show Cd oDec ob_oDec = kDec by unfold kDec; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_TMV : Cd oTMV ob_oTMV + 1 ≤ Cs := by
  rw [show Cd oTMV ob_oTMV = kTMV by unfold kTMV; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_MD : Cd oMD ob_oMD + 1 ≤ Cs := by
  rw [show Cd oMD ob_oMD = kMD by unfold kMD; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_Unpack : Cd oUnpack ob_oUnpack + 1 ≤ Cs := by
  rw [show Cd oUnpack ob_oUnpack = kUnpack by unfold kUnpack; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_Parse : Cd oParse ob_oParse + 1 ≤ Cs := by
  rw [show Cd oParse ob_oParse = kParse by unfold kParse; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_LR : Cd oLR ob_oLR + 1 ≤ Cs := by
  rw [show Cd oLR ob_oLR = kLR by unfold kLR; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_QR : Cd oQR ob_oQR + 1 ≤ Cs := by
  rw [show Cd oQR ob_oQR = kQR by unfold kQR; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_PW : Cd oPW ob_oPW + 1 ≤ Cs := by
  rw [show Cd oPW ob_oPW = kPW by unfold kPW; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

section Small

variable (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ)

theorem wk_lt (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oLt [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oLt ob_oLt [p1] rfl (by simp; omega) ?_ hc_Lt
  rw [callGlue_eval]; simp [oLt, Ops.Lt, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_eqw (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oEqW [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oEqW ob_oEqW [p1] rfl (by simp; omega) ?_ hc_EqW
  rw [callGlue_eval]; simp [oEqW, EqW, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_keyeq (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oKeyEq [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oKeyEq ob_oKeyEq [p1, p2] rfl (by simp; omega) ?_ hc_KeyEq
  rw [callGlue_eval]; simp [oKeyEq, KeyEq, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_and :
    exactWork impl κ (.call oAnd [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oAnd ob_oAnd [] rfl (by simp) ?_ hc_And
  rw [callGlue_eval]; simp [oAnd, Ops.And, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

theorem wk_or :
    exactWork impl κ (.call oOr [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oOr ob_oOr [] rfl (by simp) ?_ hc_Or
  rw [callGlue_eval]; simp [oOr, Ops.Or, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

theorem wk_mux (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oMux [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oMux ob_oMux [p1, p2] rfl (by simp; omega) ?_ hc_Mux
  rw [callGlue_eval]; simp [oMux, Mux, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_inc (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oInc [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oInc ob_oInc [p1] rfl (by simp; omega) ?_ hc_Inc
  rw [callGlue_eval]; simp [oInc, Inc, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_unif (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oUnif [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oUnif ob_oUnif [p1, p2] rfl (by simp; omega) ?_ hc_Unif
  rw [callGlue_eval]; simp [oUnif, Uniform, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_dec (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oDec [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oDec ob_oDec [p1, p2] rfl (by simp; omega) ?_ hc_Dec
  rw [callGlue_eval]; simp [oDec, DecodeLR, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_tmv (p1 p2 p3 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M)
    (h3 : p3.eval κ env ≤ M) :
    exactWork impl κ (.call oTMV [p1, p2, p3] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oTMV ob_oTMV [p1, p2, p3] rfl (by simp; omega) ?_ hc_TMV
  rw [callGlue_eval]; simp [oTMV, TMatVec, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c3 h1 h2 h3; have := c2 h2 h3; have := c1 h1; have := cY M; omega

theorem wk_md (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oMD [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oMD ob_oMD [p1, p2] rfl (by simp; omega) ?_ hc_MD
  rw [callGlue_eval]; simp [oMD, MaskDot, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_unpack (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oUnpack [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oUnpack ob_oUnpack [p1, p2] rfl (by simp; omega) ?_
    hc_Unpack
  rw [callGlue_eval]; simp [oUnpack, Unpack, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_parse (p1 p2 p3 p4 p5 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M)
    (h3 : p3.eval κ env ≤ M) (h4 : p4.eval κ env ≤ M) (h5 : p5.eval κ env ≤ M) :
    exactWork impl κ (.call oParse [p1, p2, p3, p4, p5] ins outs) env ≤
      Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oParse ob_oParse [p1, p2, p3, p4, p5] rfl (by simp; omega)
    ?_ hc_Parse
  rw [callGlue_eval]; simp [oParse, ParseSample, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c3 h1 h2 h3; have := c2 h1 h3; have := c1 h4; have := c1 h5
  have := cY M; omega

end Small

end SigabaNeo.Lattices.PKE.Regev.Red
