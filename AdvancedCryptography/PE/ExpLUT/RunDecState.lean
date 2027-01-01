import SigabaNeoStd.Circuit.RingOps.Run
import PE.ExpLUT.RunStepHead
import PE.ExpLUT.RunLayout
import PE.ExpLUT.RunDecAlg
import PE.ExpLUT.RunDecBad

noncomputable section

noncomputable section

/-!
# The state of the decryption run

`decMid` cut into named parts, and the predicates on stores used by the value-level proof of
`DecSpec`: ring elements of a buffer read as a matrix `Fin 2 × Col K` (`MatAt`) or a row
`Col K` (`ColAt`) at an element offset.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### The parts of `decMid` -/

/-- The unpacking of the ciphertext word. -/
def decPack : Node :=
  .call ⟨Pack, Pack.payloadTM⟩ [(.mul "Cc" "N"), "K"] [{ buf := "wC", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := 0, terms := [] } }]

/-- The setup of `decMid` after `decPack`: the ciphertext, the constants `1`, `e10`, `e01`, `g1 = G⁽²⁾`, and
`Acur = A₀`, `ccur = c₀`. -/
def decConsts : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "g1", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } } (.mul "C2" "N")]

/-- The first part of an evaluation step `i`: `Ar = A G⁻¹`-products, `cr`, and the table
coefficients. -/
def evalPre : List Node := [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := 0, terms := [] } }],
      .copy { buf := "Cm", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul (.add "oa" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      .copy { buf := "Cm", idx := { base := (.mul "C2" "N"), terms := [] } } { buf := "ct", idx := { base := (.mul (.add "ccb" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "G4", 1, "N", "K"] [{ buf := "ct", idx := { base := (.mul (.add "cci" (.mul "i" "CD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Cm", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VC", idx := { base := 0, terms := [] } }, { buf := "ccur", idx := { base := 0, terms := [] } }] [{ buf := "x3", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := 0, terms := [] } }],
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }]]

/-- The rounds of an evaluation step. -/
def roundsLoop : Node :=
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .seq [
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Mid", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } }, { buf := "VM", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "M4") "N"), terms := [] } }]],
            .seq [
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VM", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.mul 2 "t") "C2")) "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.add (.mul 2 "t") 1) "M4")) "N"), terms := [] } }] [{ buf := "Gc", idx := { base := 0, terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.add (.mul 2 "t") 1) "C2")) "N"), terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
              .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "G4", 1, "N", "K"] [{ buf := "ct", idx := { base := (.mul (.add "cca" (.mul "t" "CD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VC", idx := { base := 0, terms := [] } }, { buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "x3", idx := { base := 0, terms := [] } }],
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "x2", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "C2") "N"), terms := [] } }]]]))

/-- The table accumulation of an evaluation step. -/
def lutLoop : Node :=
      .loop "j" "W" (
        .seq [
          .seq [
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }, { buf := "VG", idx := { base := 0, terms := [] } }] [{ buf := "tA", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]],
          .seq [
            .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VG", idx := { base := 0, terms := [] } }, { buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "ccur", idx := { base := 0, terms := [] } }]]])

/-- The resetting of the accumulators before `lutLoop`. -/
def evalReset : List Node := [
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "C2" "N")]

/-- One evaluation step. -/
def evalBody : Node := .seq (evalPre ++ roundsLoop :: evalReset ++ [lutLoop])

/-- The dot product with the key. -/
def finalLoop : Node :=
  .loop "i" "W" (
    .seq [
      .call ⟨RSub, RSub.tm⟩ ["BC", "N", "K"] [{ buf := "ct", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "BC" "N"), terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨Aut, Aut.tm⟩ ["BC", "N", "K", "W", "i", 0] [{ buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨VecMat, VecMat.tm⟩ ["BC", 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
      .loop "k" "J2" (
        .seq [
          .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("k", (.mul "C2" "N"))] } }, { buf := "mpk", idx := { base := (.mul (.add "oH" "C2") "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "g1", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }]])])

/-- The last terms and the decoding. -/
def decTail : List Node := [
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "Acur", idx := { base := (.mul "C2" "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }, { buf := "mpk", idx := { base := (.mul (.add "od" 1) "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "acc", idx := { base := 0, terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨Decode, Decode.tm⟩ ["N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "mu", idx := { base := 0, terms := [] } }]]

theorem decMid_eq : decMid = decPack :: decConsts ++ .loop "i" .kappa evalBody :: finalLoop :: decTail := rfl

/-! ### Values in a store -/

section State

variable (D : Dims)

/-- The matrix `A` at element `o` of buffer `b`: entry `(a, c)` at `o + a (2K) + colIdx c`. -/
def MatAt (s : Store) (b : String) (o : ℕ) (A : Matrix (Fin 2) (Col D.K) (Rg D)) : Prop :=
  ∀ (a : Fin 2) (c : Col D.K), rv D.N D.K s b (o + ((a : ℕ) * C2 D + colIdx c)) = A a c

/-- The row `v` at element `o` of buffer `b`: entry `c` at `o + colIdx c`. -/
def ColAt (s : Store) (b : String) (o : ℕ) (v : Col D.K → Rg D) : Prop :=
  ∀ c, rv D.N D.K s b (o + colIdx c) = v c

/-- The words in the store: `mpk`, `key` and `ct` hold `mpkList m`, `keyList k`, `ctList c`. -/
def WordsAt (κ : ℕ) (m : MPKt D κ) (k : Keyt D) (c : CTt D κ) (s : Store) : Prop :=
  (∀ p < nMPK D κ, rv D.N D.K s "mpk" p = (mpkList m).getD p 0) ∧
    (∀ p < nKey D, rv D.N D.K s "key" p = (keyList k).getD p 0) ∧
    ∀ p < nCT D κ, rv D.N D.K s "ct" p = (ctList c).getD p 0

/-- The tables in the store: `tab_{i W + u} = L i u` and `mode_i = 1` iff `i` is the last step. -/
def TabAt (κ W : ℕ) (L : ℕ → ℕ → ℕ) (s : Store) : Prop :=
  ∃ ta mo : Array ℕ, s.lookup "tab" = some ta ∧ s.lookup "mode" = some mo ∧
    (∀ i < κ, ∀ u < W, ta.toList.getD (i * W + u) 0 = L i u) ∧
    ∀ i < κ, mo.toList.getD i 0 = if i + 1 < κ then 0 else 1

/-- The constants of `decPre`: `e10 = (1, 0)`, `e01 = (0, 1)`, `g1 = G⁽²⁾`, and `zero = 0`. -/
def ConstAt (s : Store) : Prop :=
  rv D.N D.K s "e10" 0 = 1 ∧ rv D.N D.K s "e10" 1 = 0 ∧ rv D.N D.K s "e01" 0 = 0 ∧
    rv D.N D.K s "e01" 1 = 1 ∧ ColAt D s "g1" 0 (fun c => (setting D).G 1 c) ∧
    ∀ p < M4 D, rv D.N D.K s "zero" p = 0

end State

/-! ### The interfaces of the parts -/

/-- **The rounds of step `i`**: from `Ar = A` and `cr = c`, the blocks `j < W` of `Ar` and `cr`
are `roundsPK` and `roundsCT` after `b` rounds. -/
def RoundsSpec (S κ : ℕ) : Prop :=
  ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
  ∀ (i : ℕ), i < κ → ∀ (mpk : MPKt (dims S κ) κ) (k : Keyt (dims S κ)) (ct : CTt (dims S κ) κ)
    (s : Store) (A : Matrix (Fin 2) (Col (dims S κ).K) (Rg (dims S κ)))
    (cv : Col (dims S κ).K → Rg (dims S κ)),
    Fits (explutCircuit S) κ (envG S κ) s → WordsAt (dims S κ) κ mpk k ct s →
    MatAt (dims S κ) s "Ar" 0 A → ColAt (dims S κ) s "cr" 0 cv →
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writes roundsLoop → s'.lookup b = s.lookup b) ∧
        ∀ j < 2 ^ (dims S κ).b,
          MatAt (dims S κ) s' "Ar" (j * M4 (dims S κ))
            (roundsPK (evalPub (helperMap (dims S κ)) mpk).aut A (dims S κ).b j) ∧
          ColAt (dims S κ) s' "cr" (j * C2 (dims S κ))
            (roundsCT (evalPub (helperMap (dims S κ)) mpk).aut A
              (evalData (helperMap (dims S κ)) mpk ct).aut cv (dims S κ).b j))
      (Node.run (explutCircuit S) κ H roundsLoop (bindVar (envG S κ) "i" i) s)

/-- **The evaluation loop**: from `Acur = A₀` and `ccur = c₀`, `Acur = EvalPK(F)` and
`ccur = EvalCT(F)`, for a program `F` of `κ` steps reading position `i` at step `i` whose
tables are in the store. -/
def EvalLoopSpec (S κ : ℕ) : Prop :=
  ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
  ∀ (mpk : MPKt (dims S κ) κ) (k : Keyt (dims S κ)) (ct : CTt (dims S κ) κ) (F : BP (Pos κ)),
    F.T = κ → (∀ i (h : i < κ), F.read i = ⟨i, h⟩) →
  ∀ s : Store, Fits (explutCircuit S) κ (envG S κ) s → WordsAt (dims S κ) κ mpk k ct s →
    TabAt κ (2 ^ (dims S κ).b) F.table s → ConstAt (dims S κ) s →
    MatAt (dims S κ) s "Acur" 0 mpk.A0 → ColAt (dims S κ) s "ccur" 0 ct.c0 →
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writes (.loop "i" .kappa evalBody) → s'.lookup b = s.lookup b) ∧
        MatAt (dims S κ) s' "Acur" 0 (keyPK (helperMap (dims S κ)) mpk F) ∧
        ColAt (dims S κ) s' "ccur" 0 (evalCiphertext (helperMap (dims S κ)) mpk F ct))
      (Node.run (explutCircuit S) κ H (.loop "i" .kappa evalBody) (envG S κ) s)

/-- **The dot product with the key and the decoding**: from `Acur = A_F`, `ccur = c_F` and
`acc = 0`, the bit `mu` is the decryption. -/
def TailSpec (S κ : ℕ) : Prop :=
  ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
  ∀ (mpk : MPKt (dims S κ) κ) (k : Keyt (dims S κ)) (ct : CTt (dims S κ) κ) (F : BP (Pos κ))
    (s : Store), Fits (explutCircuit S) κ (envG S κ) s → WordsAt (dims S κ) κ mpk k ct s →
    ConstAt (dims S κ) s → rv (dims S κ).N (dims S κ).K s "acc" 0 = 0 →
    MatAt (dims S κ) s "Acur" 0 (keyPK (helperMap (dims S κ)) mpk F) →
    ColAt (dims S κ) s "ccur" 0 (evalCiphertext (helperMap (dims S κ)) mpk F ct) →
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writesAll (finalLoop :: decTail) → s'.lookup b = s.lookup b) ∧
        s'.lookup "mu" = some #[(decrypt (decodeBit (dims S κ).N_pos) (helperMap (dims S κ)) mpk F k
          ct).toNat])
      (Node.runAll (explutCircuit S) κ H (finalLoop :: decTail) (envG S κ) s)

/-- **The parsing of a well-formed input** and the unpacking of the ciphertext: `vok = 1`, the
words and the tables in the store, and the buffers `zero`, `acc`, `e10`, `e01` untouched. -/
def HeadSpec : Prop :=
  ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
  ∀ (t : ℕ) (mpk : MPKt (Dk (t + 1)) (t + 1)) (k : Keyt (Dk (t + 1)))
    (F : Growing.Program Sw (t + 1)) (ct : CTt (Dk (t + 1)) (t + 1)) (s0 : Store),
    Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s0 →
    s0.lookup "din" = some (chunks (envG Sw (t + 1) "Din") 1
      (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
        Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct])).toArray →
    s0.lookup "dlen" = some #[min (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
        Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct]).length
        (envG Sw (t + 1) "Din" * 1) % 2 ^ envG Sw (t + 1) "Wl"] →
    Good NF (fun s => Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s ∧
        s.lookup "vok" = some #[1] ∧ WordsAt (Dk (t + 1)) (t + 1) mpk k ct s ∧
        TabAt (t + 1) (2 ^ (Dk (t + 1)).b)
          (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)).table s ∧
        ∀ b ∈ ["zero", "acc", "e10", "e01"], s.lookup b = s0.lookup b)
      (Node.runAll (explutCircuit Sw) (t + 1) H (decHead ++ [decPack]) (envG Sw (t + 1)) s0)

end AdvancedCryptography.ExpLUT.Arch
