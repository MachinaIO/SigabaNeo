import PE.ExpLUT.RunKeyGenComponent

noncomputable section

/-!
# The run of `keyGen`: the parts and their interfaces

`keyMid = keyMidA ++ keyMidB ++ keyMidC1 ++ keyMidC2` (`keyMid_split`): the evaluation of `A_F`,
the proposal of box rejection, the shifted target with its decomposition, and the key with its
test and the output word. The buffers of ring elements are described by functions `ℕ → Rg D`
read off the lists of `PE.ExpLUT.Words` (`mpkF`, `trF`, `keyF`, `matF`, `zF`).

The statements of the parts (`HeadPart`, `PartA`, `PartC1`, `PartC2`, `EndPart`) are the interfaces
between the files `RunKeyGen*`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### The parts of `keyMid` -/

/-- The evaluation of `A_F` (`keyMid`, nodes `0`–`5`). -/
def keyMidA : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "g0", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := 0, terms := [] } }],
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Mid", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } }, { buf := "VM", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "M4") "N"), terms := [] } }]])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .loop "j" "W" (
        .seq [
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
          .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
          .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }, { buf := "VG", idx := { base := 0, terms := [] } }] [{ buf := "tA", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]])])]

/-- The proposal of box rejection (`keyMid`, nodes `6`–`7`). -/
def keyMidB : List Node := [
  .loop "i" "W" (
    .call ⟨SampleBox, SampleBox.tm⟩ ["mb", "N", "K", "bxB"] [] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]),
  .call ⟨SampleBox, SampleBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB"] [] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }]]

/-- The shifted target and its decomposition (`keyMid`, nodes `8`–`15`). -/
def keyMidC1 : List Node := [
  .loop "i" "W" (
    .seq [
      .call ⟨Aut, Aut.tm⟩ ["mb", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨VecMat, VecMat.tm⟩ ["mb", 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }],
      .loop "k" "J2" (
        .seq [
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]])]),
  .loop "t" "b" (
    .seq [
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 0] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul (.add "kE" "C2") "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 1] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]]),
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "W" "N"),
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } } "N",
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }, { buf := "yk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
  .call ⟨GDec, GDec.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "zk", idx := { base := 0, terms := [] } }]]

/-- The key, its test and the output (`keyMid`, nodes `16`–`22`). -/
def keyMidC2 : List Node := [
  .loop "i" "W" (
    .seq [
      .copy { buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } } { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } } (.mul "K" "N"),
      .call ⟨Aut, Aut.tm⟩ ["Tn", "N", "K", "W", "i", 0] [{ buf := "tr", idx := { base := 0, terms := [] } }] [{ buf := "sT", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["mb", "K", 1, "N", "K"] [{ buf := "sT", idx := { base := 0, terms := [] } }, { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ ["mb", "N", "K"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }, { buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]]),
  .call ⟨InBox, InBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }] [{ buf := "bok", idx := { base := 0, terms := [] } }],
  .loop "i" "W" (
    .seq [
      .call ⟨InBox, InBox.tm⟩ ["mb", "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "tok", idx := { base := 0, terms := [] } }],
      .select { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]),
  .call ⟨Mask, Mask.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "bok", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]]

theorem keyMid_split : keyMid = keyMidA ++ keyMidB ++ keyMidC1 ++ keyMidC2 := rfl

/-! ### Buffers as functions -/

noncomputable section

variable (D : Dims)

/-- Element `r` of a list of ring elements (`0` past the end). -/
def lget (l : List (Rg D)) (r : ℕ) : Rg D := l.getD r 0

/-- The ring elements of a public key. -/
def mpkF {κ : ℕ} (m : MPKt D κ) : ℕ → Rg D := lget D (mpkList m)

/-- The trapdoor `T`, row-major. -/
def trList (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) : List (Rg D) :=
  (fins D.mb).flatMap fun w => (fins (setting D).τ).map fun c => T w c

/-- The ring elements of the trapdoor. -/
def trF (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) : ℕ → Rg D := lget D (trList D T)

/-- The ring elements of a key. -/
def keyF (k : Keyt D) : ℕ → Rg D := lget D (keyList k)

/-- The ring elements of a `2 × 2K` matrix, row-major. -/
def matF (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : ℕ → Rg D := lget D (matL A)

/-- The first row of the gadget: `g_q` for `q < K`, then `0`. -/
def g0F : ℕ → Rg D := fun q => if q < D.K then gad D.N D.K q else 0

/-- Gadget coordinates `z_{(i, c)}` at `i K + c`. -/
def zF (z : Samplers.ZI D → Rg D) : ℕ → Rg D := fun q =>
  if h : q < 2 ^ D.b * D.K then
    z (⟨q / D.K, (Nat.div_lt_iff_lt_mul (by have := D.K_pos; omega)).mpr h⟩,
      ⟨q % D.K, Nat.mod_lt _ D.K_pos⟩)
  else 0

/-- The lookup tables of the steps `i < κ`, `W` entries each. -/
def tabL (S κ : ℕ) (F : BP (Pos κ)) : List ℕ :=
  (List.range κ).flatMap fun i => (List.range (2 ^ (dims S κ).b)).map fun u => F.table i u

/-- The modes of the steps: `1` at the last one. -/
def modeL (κ : ℕ) : List ℕ := (List.range κ).map fun i => if i + 1 < κ then 0 else 1

/-- **One try of box rejection** on the proposal `p` (the map of `boxSample`, with the real
trapdoor, at `dims S κ`). -/
def boxOut (S κ : ℕ) (msk : MSKt (dims S κ) κ) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) :
    Option ((Samplers.PI (dims S κ) → Rg (dims S κ)) × (Samplers.ZI (dims S κ) → Rg (dims S κ))) :=
  if p - realTrap msk.T (Samplers.dec S κ (keyTarget msk.mpk - pubShort (helperMap (dims S κ)) msk.mpk F p))
      ∈ Samplers.Small S κ then
    some (p - realTrap msk.T (Samplers.dec S κ (keyTarget msk.mpk -
        pubShort (helperMap (dims S κ)) msk.mpk F p)),
      Samplers.dec S κ (keyTarget msk.mpk - pubShort (helperMap (dims S κ)) msk.mpk F p))
  else none

/-- The gadget coordinates of the proposal `p`: `dec (d₁ δ₁ − M_F (p, 0))`. -/
def zOf (S κ : ℕ) (msk : MSKt (dims S κ) κ) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) : Samplers.ZI (dims S κ) → Rg (dims S κ) :=
  Samplers.dec S κ (keyTarget msk.mpk - pubShort (helperMap (dims S κ)) msk.mpk F p)

end

/-! ### The interfaces -/

section Parts

variable (S κ : ℕ)

/-- The store before `keyMidA`. -/
def PreA (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ)) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧
  HasR (dims S κ).N (dims S κ).K s "mpk" (envG S κ "P") (mpkF (dims S κ) mpk) ∧
  s.lookup "tab" = some (tabL S κ F).toArray ∧
  s.lookup "mode" = some (modeL κ).toArray ∧
  s.lookup "zbit" = some #[0] ∧
  HasR (dims S κ).N (dims S κ).K s "e10" 2 0 ∧
  HasR (dims S κ).N (dims S κ).K s "e01" 2 0 ∧
  HasR (dims S κ).N (dims S κ).K s "zero" (envG S κ "M4" + envG S κ "W") 0 ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "Ar" (envG S κ "W" * envG S κ "M4") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "aG" (envG S κ "M4") g)

/-- The buffers `keyMidA` writes. -/
def writesA : List String :=
  ["one", "e10", "e01", "g0", "Acur", "VA", "Ar", "coef", "Ak", "Mid", "VM", "aG", "VG", "tA"]

/-- The store after `keyMidA`: `Acur` holds `A_F = EvalPK(F, mpk)` after the `κ` steps, `g0` the
first row of the gadget. -/
def PostA (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ)) (s s' : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s' ∧
  HasR (dims S κ).N (dims S κ).K s' "Acur" (envG S κ "M4")
    (matF (dims S κ) (evalPKAt F (evalPub (helperMap (dims S κ)) mpk) κ)) ∧
  HasR (dims S κ).N (dims S κ).K s' "g0" (envG S κ "C2") (g0F (dims S κ)) ∧
  ∀ b, b ∉ writesA → s'.lookup b = s.lookup b

/-- **Part A**: `keyMidA` evaluates `A_F`. -/
def PartA : Prop :=
  ∀ (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ)), F.T = κ → (∀ i < κ, (F.read i : ℕ) = i) →
    (∀ i < κ, ∀ u < 2 ^ (dims S κ).b, F.table i u < 2 ^ (dims S κ).b) →
    ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
      (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
    ∀ s, PreA S κ mpk F s →
      Good NF (PostA S κ mpk F s) (Node.runAll (explutCircuit S) κ H keyMidA (envG S κ) s)

/-- The store before `keyMidC1`: the proposal `p` in the short coordinates of `key`. -/
def PreC (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ))
    (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧
  HasR (dims S κ).N (dims S κ).K s "mpk" (envG S κ "P") (mpkF (dims S κ) msk.mpk) ∧
  HasR (dims S κ).N (dims S κ).K s "tr" (envG S κ "Tn") (trF (dims S κ) msk.T) ∧
  HasR (dims S κ).N (dims S κ).K s "Acur" (envG S κ "M4")
    (matF (dims S κ) (keyPK (helperMap (dims S κ)) msk.mpk F)) ∧
  HasR (dims S κ).N (dims S κ).K s "g0" (envG S κ "C2") (g0F (dims S κ)) ∧
  HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC") (keyF (dims S κ) (assemble p 0)) ∧
  HasR (dims S κ).N (dims S κ).K s "zero" (envG S κ "M4" + envG S κ "W") 0 ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "yk" (envG S κ "W") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "gk" (envG S κ "W") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "tg" (envG S κ "W") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sB" (envG S κ "BC") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sT" (envG S κ "Tn") g)

/-- The store after `keyMidC1` (and before `keyMidC2`): `zk` holds `dec (d₁ δ₁ − M_F (p, 0))`. -/
def PreC2 (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ))
    (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧
  HasR (dims S κ).N (dims S κ).K s "mpk" (envG S κ "P") (mpkF (dims S κ) msk.mpk) ∧
  HasR (dims S κ).N (dims S κ).K s "tr" (envG S κ "Tn") (trF (dims S κ) msk.T) ∧
  HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC") (keyF (dims S κ) (assemble p 0)) ∧
  HasR (dims S κ).N (dims S κ).K s "zk" (envG S κ "W" * envG S κ "K")
    (zF (dims S κ) (zOf S κ msk F p)) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sB" (envG S κ "BC") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sT" (envG S κ "Tn") g)

/-- **Part C1**: `keyMidC1` computes the decomposition of the shifted target. -/
def PartC1 : Prop :=
  ∀ (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ)),
    ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
      (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
    ∀ s, PreC S κ msk F p s →
      Good NF (fun s' => PreC2 S κ msk F p s' ∧ s'.lookup "vok" = s.lookup "vok")
        (Node.runAll (explutCircuit S) κ H keyMidC1 (envG S κ) s)

/-- The framed secret key word of the outcome of box rejection. -/
noncomputable def koutOf (msk : MSKt (dims S κ) κ) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) : List ℕ :=
  bitsToNats (frameBits (skWord (dims S κ) msk.mpk (keyOfOutput (boxOut S κ msk F p))))

/-- **Part C2**: `keyMidC2` computes the key, tests it and frames the secret key word. -/
def PartC2 : Prop :=
  ∀ (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ)),
    ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
      (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
    ∀ s, PreC2 S κ msk F p s →
      Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧ s'.lookup "vok" = s.lookup "vok" ∧
          s'.lookup "kout" = some (koutOf S κ msk F p).toArray)
        (Node.runAll (explutCircuit S) κ H keyMidC2 (envG S κ) s)

/-- **The end**: with `vok = 1`, `keyEnd` keeps the framed word `kout` and sets its length. -/
def EndPart : Prop :=
  ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
      (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
    ∀ (w : List Bool), w.length = envG S κ "Lsk" →
    ∀ s, Fits (explutCircuit S) κ (envG S κ) s → s.lookup "vok" = some #[1] →
      s.lookup "kout" = some (bitsToNats (frameBits w)).toArray →
      Good NF (fun s' => s'.lookup "kout" = some (bitsToNats (frameBits w)).toArray ∧
          s'.lookup "klo" = some #[(2 * envG S κ "Lsk" + 1) % 2 ^ envG S κ "Wl"])
        (Node.runAll (explutCircuit S) κ H keyEnd (envG S κ) s)

end Parts

/-- **The parsing of a well-formed input**: at `κ = t + 1`, on the input
`(given, mskWord msk, tableWord F)`, `keyHead` ends with `vok = 1`, the public key in `mpk`, the
trapdoor in `tr`, the lookup tables of `F` in `tab` and the modes in `mode`. -/
def HeadPart : Prop :=
  ∀ (t : ℕ) (msk : MSKt (Dk (t + 1)) (t + 1)) (F : Growing.Program Sw (t + 1)),
    ∀ {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
      (H : Handler m) (NF : NoFail m), (∀ n, NF.P (H.coins n)) →
    ∀ s0, Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s0 →
      s0.lookup "kin" = some (chunks (envG Sw (t + 1) "Kin") 1
        (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
          Growing.tableWord Growing.width_pos (t + 1) F])).toArray →
      s0.lookup "klen" = some #[min (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
          Growing.tableWord Growing.width_pos (t + 1) F]).length (envG Sw (t + 1) "Kin" * 1) %
            2 ^ envG Sw (t + 1) "Wl"] →
      Good NF (fun s => Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s ∧
          s.lookup "vok" = some #[1] ∧
          HasR (Dk (t + 1)).N (Dk (t + 1)).K s "mpk" (envG Sw (t + 1) "P") (mpkF (Dk (t + 1)) msk.mpk) ∧
          HasR (Dk (t + 1)).N (Dk (t + 1)).K s "tr" (envG Sw (t + 1) "Tn") (trF (Dk (t + 1)) msk.T) ∧
          s.lookup "tab" = some (tabL Sw (t + 1)
            (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))).toArray ∧
          s.lookup "mode" = some (modeL (t + 1)).toArray ∧
          ∀ b, b ∉ writesAll keyHead → s.lookup b = s0.lookup b)
        (Node.runAll (explutCircuit Sw) (t + 1) H keyHead (envG Sw (t + 1)) s0)

/-- The output word of `keyGen` with `vok = 1`: the framed word and its length. -/
def WordPart : Prop :=
  ∀ (κ : ℕ) (w : List Bool), w.length = envG Sw κ "Lsk" →
    Program.wordOf [(bitsToNats (frameBits w), 1),
      ([(2 * envG Sw κ "Lsk" + 1) % 2 ^ envG Sw κ "Wl"], envG Sw κ "Wl")] = encodeTuple [w]

end AdvancedCryptography.ExpLUT.Arch
