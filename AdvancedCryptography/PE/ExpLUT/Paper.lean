import PE.ExpLUT.RunSetupLaw
import PE.ExpLUT.RunEncSpec
import PE.ExpLUT.RunKeyGen
import PE.ExpLUT.RunDecFinal
import PE.ExpLUT.RunSim
import SigabaNeo.Trusted.Paper

/-! # A mathematical presentation of the ExpLUT implementation

Each page uses the same joint sample as its execution theorem. In particular the two
uses of the helpers and of the bottom rows in encryption share their respective draws.
The two algorithms accepting a nonempty table have the positive parameter domain.
-/

namespace AdvancedCryptography.ExpLUT.Arch.Paper

open SigabaNeo SigabaNeo.Paper Cslib Cslib.Probability Dim Matrix
open AdvancedCryptography.PE.BranchingProgram

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Abstract dimensions keep the proof of a size-independent layout independent of the
numeric parameter schedule. -/
private def shape {Γ : Scope} {α : Type} (body : Calculation Γ α) (args : List Formula) : Layout :=
  ⟨Γ.map Prod.fst, body.rows, body.outputs, [], args⟩

abbrev BRow (D : Dims) := BCol (Wb D) (setting D).τ → Rg D
abbrev Block (D : Dims) := Matrix (Fin 2) (BCol (Wb D) (setting D).τ) (Rg D)
abbrev Trap (D : Dims) := Matrix (Wb D) (Fin (setting D).τ) (Rg D)
abbrev Coins (D : Dims) (κ : ℕ) := SetupCoins (setting D) (Wb D) (Jh D) (Pos κ)

abbrev Row (D : Dims) := Col (setting D).τ → Rg D
abbrev Mat (D : Dims) := Matrix (Fin 2) (Col (setting D).τ) (Rg D)
abbrev Secret (D : Dims) := Fin 2 → Rg D
abbrev Helpers (D : Dims) := Jh D → Row D
abbrev BitPos (D : Dims) := Fin (setting D).b
abbrev Digit (D : Dims) := Dig (setting D).τ
abbrev Public (D : Dims) (κ : ℕ) := Block D × (Jh D → Mat D) × (Pos κ → Row D) ×
  Mat D × (Pos κ → Digit D → Mat D) × (BitPos D → Digit D → Mat D) × Secret D

def setupScope (D : Dims) (κ : ℕ) : Scope :=
  [(.abar, Wb D → Rg D), (.T, Trap D), (.g, Fin (setting D).τ → Rg D),
   (.B2, BRow D), (.H, Jh D → Mat D), (.a, Pos κ → Row D), (.A0, Mat D),
   (.Ain, Pos κ → Digit D → Mat D), (.Aaut, BitPos D → Digit D → Mat D), (.d, Secret D)]

def setupBody (D : Dims) (κ : ℕ) :
    Calculation (setupScope D κ) (Public D κ × Public D κ × Trap D) :=
  .bind .firstRow (.columns (.var .abar) (.sub (.var .g) (.vecMat (.var .abar) (.var .T)))) <|
  .bind .B (.rows (.var .firstRow) (.var .B2)) <|
  .share .mpk (.pair (.var .B) (.pair (.var .H) (.pair (.var .a) (.pair (.var .A0)
    (.pair (.var .Ain) (.pair (.var .Aaut) (.var .d))))))) <|
  .output .msk (.pair (.var .mpk) (.var .T))

def publicPart (D : Dims) (κ : ℕ) (p : Public D κ) : MPKt D κ :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩

def setupBindings (D : Dims) (κ : ℕ) (r : Coins D κ) : Values (setupScope D κ) :=
  (r.Abar, r.T, (setting D).D.g, r.B2, r.H, r.a, r.A0, r.Ain, r.Aaut, r.d, ())

def setupPack (D : Dims) (κ : ℕ) (out : Public D κ × Public D κ × Trap D) :=
  encodeTuple [mpkWord D (publicPart D κ out.1), mskWord D ⟨publicPart D κ out.2.1, out.2.2⟩]

abbrev setupModel (κ : ℕ) : Model where
  Input := Unit
  Draw := Coins (Dk κ) κ
  ctx := setupScope (Dk κ) κ
  Result := Public (Dk κ) κ × Public (Dk κ) κ × Trap (Dk κ)
  arguments := .framed (given κ) []
  bind _ := setupBindings (Dk κ) κ
  body := setupBody (Dk κ) κ
  pack := setupPack (Dk κ) κ

def ringSource (D : Dims) := Source.named .ringLaw (Samplers.unifRingLaw D)

def setupDraw (κ : ℕ) (_ : Unit) :=
  let D := Dk κ
  let S := setting D
  let U := ringSource D
  let row := Source.iid (Col S.τ) .twoTau U
  let mat := Source.iid (Fin 2) .two row
  let table := Source.iid (Dig S.τ) .dSet mat
  Sampler.take .abar (.iid (Wb D) .mBar U) fun Abar ↦
  Sampler.take .T (.iid (Wb D) .mBar (.iid (Fin S.τ) .tau (.named .chiT (Samplers.χT Sw κ)))) fun T ↦
  Sampler.take .B2 (.iid (BCol (Wb D) S.τ) .mB U) fun B2 ↦
  Sampler.take .H (.iid (Jh D) .hSet mat) fun H ↦
  Sampler.take .a (.iid (Pos κ) .ell row) fun a ↦
  Sampler.take .A0 mat fun A0 ↦
  Sampler.take .Ain (.iid (Pos κ) .ell table) fun Ain ↦
  Sampler.take .Aaut (.iid (Fin S.b) .kSet table) fun Aaut ↦
  Sampler.last .d (.iid (Fin 2) .two U) fun d ↦
    (⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩ : Coins (Dk κ) κ)

private theorem setupStable (D E : Dims) (k l : ℕ) (args : List Formula) :
    shape (setupBody D k) args = shape (setupBody E l) args := rfl

theorem setupDraw_eq (κ : ℕ) (x : Unit) : (setupDraw κ x).run =
    setupCoinsLawU (Dk κ) κ (Samplers.unifRingLaw (Dk κ)) (Samplers.χT Sw κ) := by
  simp only [setupDraw, Sampler.run, Source.law, ringSource, setupCoinsLawU, fam]

theorem setupEval (D : Dims) (κ : ℕ) (r : Coins D κ) :
    setupPack D κ ((setupBody D κ).eval (setupBindings D κ r)) =
      encodeTuple [mpkWord D (setup r).1, mskWord D (setup r).2] := by rfl

def setupPage : Page explut 0 where
  algorithm := "setup"
  model := setupModel
  inhabited _ := ⟨()⟩
  law := .closed setupDraw (by
    intro κ arg
    change (prog κ "setup").run (encodeTuple [given κ]) = _
    rw [setupSpec, setupLawU, PMF.map_comp, setupDraw_eq]
    refine congrArg (fun f ↦ PMF.map f _) (funext fun r ↦ ?_)
    simp only [Function.comp_apply, Model.output, setupModel, setupEval])
  stable κ := setupStable (Dk κ) (Dk 0) κ 0 ((setupModel 0).arguments.formulas)
  valid := by decide +kernel

abbrev CTParts (D : Dims) (κ : ℕ) :=
  BRow D × Helpers D × (BitPos D → Digit D → Row D) × (Pos κ → Row D) ×
    (Pos κ → Digit D → Row D) × Row D × Rg D

def packParts (D : Dims) (κ : ℕ) (out : CTParts D κ) : List Bool :=
  encodeTuple [ctWord D (κ := κ)
    ⟨out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2⟩]

/-- Group the components in the order of the ciphertext structure. -/
def ciphertext (D : Dims) (κ : ℕ) (Γ : Scope) : Scope :=
  [(.cm, Rg D), (.c0, Row D), (.cin, Pos κ → Digit D → Row D),
    (.caut, BitPos D → Digit D → Row D), (.cBot, Pos κ → Row D),
    (.h, Helpers D), (.b, BRow D)] ++ Γ

def returnCT (D : Dims) (κ : ℕ) (Γ : Scope) :
    Calculation (ciphertext D κ Γ) (CTParts D κ) :=
  .output .ct (.pair (.var .b) (.pair (.var .h) (.pair (.var .caut) (.pair (.var .cBot)
    (.pair (.var .cin) (.pair (.var .c0) (.var .cm)))))))

abbrev EncInput (κ : ℕ) := MPKt (Dk κ) κ × Growing.Attribute κ × Bool
abbrev EncRandom (κ : ℕ) :=
  EncCoins (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ)

def encScope (D : Dims) (κ : ℕ) : Scope :=
  [(.sbar, Rg D), (.B, Block D), (.eb, BRow D),
   (.H, Jh D → Mat D), (.sigmaH, Jh D → Rg D → Rg D), (.G, Mat D), (.e, Helpers D),
   (.a, Pos κ → Row D), (.X, Rg D), (.w, ℕ), (.x, Pos κ → ℕ), (.ebot, Pos κ → Row D),
   (.sigmaK, BitPos D → Rg D → Rg D), (.Aaut, BitPos D → Digit D → Mat D),
   (.aut, ((Jh D → Mat D) × Helpers D) → BitPos D → Mat D), (.digits, Mat D → Digit D → Rg D),
   (.eaut, BitPos D → Digit D → Row D), (.Ain, Pos κ → Digit D → Mat D),
   (.ein, Pos κ → Digit D → Row D), (.A0, Mat D), (.e0, Row D), (.d, Secret D),
   (.em, Rg D), (.ceilHalf, Rg D), (.m, Rg D)]

def encBindings (D : Dims) (κ : ℕ) (arg : MPKt D κ × Growing.Attribute κ × Bool)
    (r : EncCoins (setting D) (Wb D) (Jh D) (Pos κ)) : Values (encScope D κ) :=
  let S := setting D
  let M := helperMap D
  let mpk := arg.1
  (r.s, mpk.B, r.eb, mpk.H, (fun j a ↦ S.E.σ (S.idx (M.je j)) a), S.G, r.eh,
   mpk.a, S.E.X, Sw, Predicate.attr arg.2.1, r.ein, (fun t a ↦ S.E.σ (S.kf t) a),
   mpk.Aaut, (fun p ↦ autGC M p.1 p.2), digits S, r.eaut, mpk.Ain, r.edin, mpk.A0, r.e0, mpk.d,
   r.em, half D, msgR D arg.2.2, ())

set_option maxHeartbeats 1500000 in
def encBody (D : Dims) (κ : ℕ) : Calculation (encScope D κ) (CTParts D κ) :=
  .bind .s (.vec₂ (α := Rg D) (.var .sbar) .one) <|
  .bind .vHelp (.family (ι := Jh D) .j <|
    .vec₂ (α := Rg D) (.app (.atIndex (.var .sigmaH) (.var .j)) (.var .sbar)) .one) <|
  .bind .vAut (.family (ι := BitPos D) .k <|
    .vec₂ (α := Rg D) (.app (.atIndex (.var .sigmaK) (.var .k)) (.var .sbar)) .one) <|
  .bind .b (.add (.vecMat (.var .s) (.var .B)) (.var .eb)) <|
  .bind .h (.family (ι := Jh D) .j
    (.add (.sub (.vecMat (.var .s) (.atIndex (.var .H) (.var .j)))
                (.vecMat (.atIndex (.var .vHelp) (.var .j)) (.var .G)))
      (.atIndex (.var .e) (.var .j)))) <|
  .bind .cBot (.family (ι := Pos κ) .t
    (.add (.add (.neg (.scale (α := Rg D) (.var .sbar) (.atIndex (.var .a) (.var .t))))
      (.vecMat (.scale (α := Rg D) (.pow (α := Rg D) (.var .X) (.mul (α := ℕ) (.var .w) (.atIndex (.var .x) (.var .t))))
        (.var .s)) (.var .G))) (.atIndex (.var .ebot) (.var .t)))) <|
  .bind .Caut (.family (ι := BitPos D) .k
    (.atIndex (.app (.var .aut) (.pair (.var .H) (.var .h))) (.var .k))) <|
  .bind .Cin (.family (ι := Pos κ) .t
    (.rows (.atIndex (.var .a) (.var .t)) (.atIndex (.var .cBot) (.var .t)))) <|
  .bind .caut (.family (ι := BitPos D) .k <| .family (ι := Digit D) .i <|
    .add (.sub (.vecMat (.atIndex (.var .vAut) (.var .k))
        (.atIndex (.atIndex (.var .Aaut) (.var .k)) (.var .i)))
      (.vecMat (.scale (.atIndex (.app (.var .digits) (.atIndex (.var .Caut) (.var .k))) (.var .i))
        (.atIndex (.var .vAut) (.var .k))) (.var .G)))
      (.atIndex (.atIndex (.var .eaut) (.var .k)) (.var .i))) <|
  .bind .cin (.family (ι := Pos κ) .t <| .family (ι := Digit D) .i <|
    .add (.sub (.vecMat (.var .s) (.atIndex (.atIndex (.var .Ain) (.var .t)) (.var .i)))
      (.vecMat (.scale (.atIndex (.app (.var .digits) (.atIndex (.var .Cin) (.var .t))) (.var .i))
        (.var .s)) (.var .G)))
      (.atIndex (.atIndex (.var .ein) (.var .t)) (.var .i))) <|
  .bind .c0 (.add (.sub (.vecMat (.var .s) (.var .A0))
                         (.vecMat (.var .s) (.var .G))) (.var .e0)) <|
  .bind .cm (.add (.add (.dot (.var .s) (.var .d)) (.var .em))
      (.mul (α := Rg D) (.var .ceilHalf) (.var .m))) <|
  .output .ct (.pair (.var .b) (.pair (.var .h) (.pair (.var .caut) (.pair (.var .cBot)
    (.pair (.var .cin) (.pair (.var .c0) (.var .cm)))))))

abbrev encModel (κ : ℕ) : Model where
  Input := EncInput κ
  Draw := EncRandom κ
  ctx := encScope (Dk κ) κ
  Result := CTParts (Dk κ) κ
  arguments := .framed (given κ)
    [(.name .mpk, fun a ↦ mpkWord (Dk κ) a.1), (.name .x, fun a ↦ Growing.encAttribute κ a.2.1),
     (.name .m, fun a ↦ [a.2.2])]
  bind := encBindings (Dk κ) κ
  body := encBody (Dk κ) κ
  pack := packParts (Dk κ) κ

def encDraw (κ : ℕ) (_ : EncInput κ) :=
  let D := Dk κ
  let err := Source.named .chiE (Samplers.χe Sw κ)
  let flood := Source.iid (Col (setting D).τ) .twoTau (.named .chiFl (Samplers.χfl Sw κ))
  Sampler.take .sbar (.named .chiS (Samplers.χs Sw κ)) fun s ↦
  Sampler.take .eb (.iid (BCol (Wb D) (setting D).τ) .mB err) fun eb ↦
  Sampler.take .e (.iid (Jh D) .hSet (.iid (Col (setting D).τ) .twoTau err)) fun eh ↦
  Sampler.take .eaut (.iid (BitPos D × Digit D) .autDig flood) fun eaut ↦
  Sampler.take .ebot (.iid (Pos κ) .ell flood) fun ein ↦
  Sampler.take .ein (.iid (Pos κ × Digit D) .posDig flood) fun edin ↦
  Sampler.take .e0 flood fun e0 ↦
  Sampler.last .em err fun em ↦
    (⟨s, eb, eh, fun t d ↦ eaut (t, d), ein, fun t d ↦ edin (t, d), e0, em⟩ : EncRandom κ)

private theorem encStable (D E : Dims) (k l : ℕ) (args : List Formula) :
    shape (encBody D k) args = shape (encBody E l) args := rfl

theorem encDraw_eq (κ : ℕ) (x : EncInput κ) : (encDraw κ x).run =
    encCoinsLaw (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ)
      (Samplers.χs Sw κ) (Samplers.χe Sw κ) (Samplers.χfl Sw κ) := by
  simp only [encDraw, Sampler.run, Source.law, encCoinsLaw, iidLaw, iidFam]

set_option maxHeartbeats 3000000 in
theorem encEval (D : Dims) (κ : ℕ) (a : MPKt D κ × Growing.Attribute κ × Bool)
    (r : EncCoins (setting D) (Wb D) (Jh D) (Pos κ)) :
    (encBody D κ).eval (encBindings D κ a r) =
    let c := encrypt (helperMap D) Sw (half D) a.1 (Predicate.attr a.2.1) (msgR D a.2.2) r
    (c.b, c.h, c.caut, c.cinBot, c.cin, c.c0, c.cm) := by rfl

theorem packCiphertext (D : Dims) (κ : ℕ) (c : CTt D κ) :
    packParts D κ (c.b, c.h, c.caut, c.cinBot, c.cin, c.c0, c.cm) =
    encodeTuple [ctWord D c] := by cases c; rfl

private theorem encInput_eq (κ : ℕ) (a : EncInput κ) :
    (encModel κ).input a = encodeTuple [given κ, mpkWord (Dk κ) a.1, Growing.encAttribute κ a.2.1, [a.2.2]] := by
  dsimp only [Model.input, encModel, Arguments.encode, List.map]

def encPage : Page explut 0 where
  algorithm := "enc"
  model := encModel
  inhabited κ := by
    obtain ⟨r, _⟩ := (setupDraw κ ()).run.support_nonempty
    exact ⟨(setup r).1, (fun _ ↦ 0), false⟩
  law := .closed encDraw (by
    intro κ arg
    change (prog κ "enc").run ((encModel κ).input arg) = _
    rw [encInput_eq, encSpec, encLaw, PMF.map_comp, encDraw_eq]
    refine congrArg (fun f ↦ PMF.map f _) (funext fun r ↦ ?_)
    simp only [Function.comp_apply, Model.output, encModel, encEval, packCiphertext])
  stable κ := by
    dsimp only [Model.layout, encModel, Arguments.formulas, List.map, Function.comp_apply, Argument.formula]
    exact encStable (Dk κ) (Dk 0) κ 0 [.atom .mpk, .atom .x, .atom .m]
  valid := by decide +kernel

abbrev Short (D : Dims) := Samplers.PI D → Rg D
abbrev Gadget (D : Dims) := Samplers.ZI D → Rg D
abbrev Target (D : Dims) := Fin (setting D).E.W → Rg D
abbrev Table (t : ℕ) := Growing.Program Sw (t + 1)
abbrev KeyInput (t : ℕ) := MSKt (Dk (t + 1)) (t + 1) × Table t

def program (t : ℕ) (f : Table t) :=
  Predicate.bp Growing.width_pos (f : LayeredProgram (PE.BranchingProgram.Symbol w8) Sw t)

def sampleTable (t : ℕ) : Table t :=
  (⟨fun _ i _ ↦ i, fun _ _ ↦ false⟩ : LayeredProgram (PE.BranchingProgram.Symbol w8) Sw t)

def keyScope (D : Dims) (κ : ℕ) : Scope :=
  [(.mpk, MPKt D κ), (.p, Short D), (.target, Target D), (.short, Short D → Target D),
    (.digits, Target D → Gadget D), (.trap, Gadget D → Short D), (.testBox, Finset (Short D)),
    (.assemble, (Short D × Gadget D) → Keyt D)]

def keyBody (D : Dims) (κ : ℕ) :
    Calculation (keyScope D κ) (MPKt D κ × Keyt D) :=
  .bind .z (.app (.var .digits) (.sub (.var .target) (.app (.var .short) (.var .p)))) <|
  .bind .x (.sub (α := Short D) (.var .p) (.app (.var .trap) (.var .z))) <|
  .bind .kF (.branch (.mem (α := Short D) (.var .x) (.var .testBox))
      (.app (.var .assemble) (.pair (.var .x) (.var .z))) (.zero (α := Keyt D))) <|
  .output .skF (.pair (.var .mpk) (.var .kF))

def keyContext (D : Dims) (κ : ℕ) (msk : MSKt D κ) (F : BP (Pos κ)) (box : Finset (Short D))
    (dec : Target D → Gadget D) (p : Short D) : Values (keyScope D κ) :=
  (msk.mpk, p, keyTarget msk.mpk, (fun v ↦ pubShort (helperMap D) msk.mpk F v),
   dec, realTrap (S := setting D) (J := Jh D) msk.T, box, (fun v ↦ assemble (S := setting D) v.1 v.2), ())

abbrev keyModel (t : ℕ) : Model where
  Input := KeyInput t
  Draw := Short (Dk (t + 1))
  ctx := keyScope (Dk (t + 1)) (t + 1)
  Result := MPKt (Dk (t + 1)) (t + 1) × Keyt (Dk (t + 1))
  arguments := .framed (given (t + 1))
    [(.name .msk, fun a ↦ mskWord (Dk (t + 1)) a.1),
     (.name .F, fun a ↦ Growing.tableWord Growing.width_pos (t + 1) a.2)]
  bind a := keyContext (Dk (t + 1)) (t + 1) a.1 (program t a.2)
    (Samplers.Small Sw (t + 1)) (Samplers.dec Sw (t + 1))
  body := keyBody (Dk (t + 1)) (t + 1)
  pack out := encodeTuple [skWord (Dk (t + 1)) out.1 out.2]

def keyDraw (t : ℕ) (_ : KeyInput t) :=
  Sampler.last .p (.box .bigBox (Samplers.Big Sw (t + 1)) (Samplers.Big_nonempty Sw (t + 1))) id

theorem keyBranch (D : Dims) (x : Short D) (z : Gadget D) (box : Finset (Short D)) :
    keyOfOutput (S := setting D) (Wb := Wb D) (J := Jh D)
        (if x ∈ box then some (x, z) else none) =
      (if decide (x ∈ box) then assemble (S := setting D) x z else 0) := by
  by_cases hx : x ∈ box <;> simp [hx, keyOfOutput] <;> rfl

private theorem keyStable (D E : Dims) (k l : ℕ) (args : List Formula) :
    shape (keyBody D k) args = shape (keyBody E l) args := rfl

theorem keyEval (D : Dims) (κ : ℕ) (msk : MSKt D κ) (F : BP (Pos κ))
    (box : Finset (Short D)) (dec : Target D → Gadget D) (p : Short D) :
    (keyBody D κ).eval (keyContext D κ msk F box dec p) =
      let z := dec (keyTarget msk.mpk - pubShort (helperMap D) msk.mpk F p)
      let x := p - realTrap msk.T z
      (msk.mpk, keyOfOutput (S := setting D) (Wb := Wb D) (J := Jh D)
        (if x ∈ box then some (x, z) else none)) := by
  dsimp only
  rw [keyBranch]
  rfl

theorem keyOutput (t : ℕ) (a : KeyInput t) (p : Short (Dk (t + 1))) :
    (keyModel t).output a p = encodeTuple [skWord (Dk (t + 1)) a.1.mpk
      (keyOfOutput (boxOut Sw (t + 1) a.1 (program t a.2) p))] := by
  simp only [Model.output, keyModel, keyEval, KGB.boxOut_def]

theorem keyDraw_eq (t : ℕ) (a : KeyInput t) :
    (keyDraw t a).run =
      PMF.uniformOfFinset (Samplers.Big Sw (t + 1)) (Samplers.Big_nonempty Sw (t + 1)) := by
  rw [keyDraw, Sampler.run, Source.law, PMF.map_id]

private theorem mapCongr {α β : Type} {p q : PMF α} {f g : α → β}
    (draws : p = q) (values : ∀ x, f x = g x) : p.map f = q.map g := by
  rw [draws, funext values]

private theorem keyInput_eq (t : ℕ) (a : KeyInput t) :
    (keyModel t).input a = encodeTuple [given (t + 1), mskWord (Dk (t + 1)) a.1,
      Growing.tableWord Growing.width_pos (t + 1) a.2] := by
  dsimp only [Model.input, keyModel, Arguments.encode, List.map]

theorem keyLaw_eq (t : ℕ) (a : KeyInput t) :
    (prog (t + 1) "keyGen").run ((keyModel t).input a) =
      (keyDraw t a).run.map ((keyModel t).output a) := by
  rw [keyInput_eq]
  refine (keyGenSpec t a.1 a.2).trans ?_
  refine (KGB.law_final Sw (t + 1) a.1 (program t a.2)).symm.trans ?_
  refine mapCongr (keyDraw_eq t a).symm ?_
  exact fun p ↦ (keyOutput t a p).symm

def keyPage : Page explut 0 where
  algorithm := "keyGen"
  start := .positive
  model := keyModel
  inhabited t := by
    obtain ⟨r, _⟩ := (setupDraw (t + 1) ()).run.support_nonempty
    exact ⟨(setup r).2, sampleTable t⟩
  law := .closed keyDraw keyLaw_eq
  stable t := by
    dsimp only [Model.layout, keyModel, Arguments.formulas, List.map, Function.comp_apply, Argument.formula]
    exact keyStable (Dk (t + 1)) (Dk (0 + 1)) (t + 1) (0 + 1) [.atom .msk, .atom .F]
  valid := by decide +kernel

abbrev DecInput (t : ℕ) :=
  MPKt (Dk (t + 1)) (t + 1) × Keyt (Dk (t + 1)) × Table t × CTt (Dk (t + 1)) (t + 1)

def decScope (D : Dims) (κ : ℕ) : Scope :=
  [(.F, BP (Pos κ)), (.mpk, MPKt D κ), (.ct, CTt D κ), (.cm, Rg D), (.dTwo, Rg D),
    (.makeY, (BP (Pos κ) × MPKt D κ × CTt D κ) → Keyt D),
    (.makeKappa, (BP (Pos κ) × MPKt D κ) → Keyt D), (.kF, Keyt D), (.decode, Rg D → Bool)]

def decBody (D : Dims) (κ : ℕ) : Calculation (decScope D κ) Bool :=
  .bind .yF (.app (.var .makeY) (.pair (.var .F) (.pair (.var .mpk) (.var .ct)))) <|
  .bind .kappaF (.app (.var .makeKappa) (.pair (.var .F) (.var .mpk))) <|
  .bind .raw (.sub (α := Rg D) (.sub (α := Rg D) (.var .cm) (.var .dTwo))
    (.dot (R := Rg D) (.sub (α := Keyt D) (.var .yF) (.var .kappaF)) (.var .kF))) <|
  .output .bit (.app (.var .decode) (.var .raw))

def decBindings (D : Dims) (κ : ℕ) (mpk : MPKt D κ) (k : Keyt D) (F : BP (Pos κ))
    (ct : CTt D κ) : Values (decScope D κ) :=
  (F, mpk, ct, ct.cm, mpk.d 1, (fun a ↦ decRow (helperMap D) a.2.1 a.1 a.2.2),
    (fun a ↦ decConst (helperMap D) a.2 a.1), k, Lattices.decodeBit D.N_pos, ())

theorem decEval (D : Dims) (κ : ℕ) (mpk : MPKt D κ) (k : Keyt D) (F : BP (Pos κ))
    (ct : CTt D κ) : (decBody D κ).eval (decBindings D κ mpk k F ct) =
    decrypt (Lattices.decodeBit D.N_pos) (helperMap D) mpk F k ct := by rfl

private theorem decStable (D E : Dims) (k l : ℕ) (args : List Formula) :
    shape (decBody D k) args = shape (decBody E l) args := rfl

abbrev decModel (t : ℕ) : Model where
  Input := DecInput t
  Draw := Unit
  ctx := decScope (Dk (t + 1)) (t + 1)
  Result := Bool
  arguments := .framed (given (t + 1))
    [(.pair .skF .mpk .kF, fun a ↦ skWord (Dk (t + 1)) a.1 a.2.1),
     (.name .F, fun a ↦ Growing.tableWord Growing.width_pos (t + 1) a.2.2.1),
     (.name .ct, fun a ↦ ctWord (Dk (t + 1)) a.2.2.2)]
  bind a _ := decBindings (Dk (t + 1)) (t + 1) a.1 a.2.1 (program t a.2.2.1) a.2.2.2
  body := decBody (Dk (t + 1)) (t + 1)
  pack m := encodeTuple [[m]]

def decDraw (t : ℕ) (_ : DecInput t) := Sampler.pure ()

def simDraw (κ : ℕ) (_ : List Bool) :=
  let D := Dk κ
  let U := ringSource D
  let row := Source.iid (Col (setting D).τ) .twoTau U
  let table := Source.iid (Digit D) .dSet row
  Sampler.take .b (.iid (BCol (Wb D) (setting D).τ) .mB U) fun b ↦
  Sampler.take .h (.iid (Jh D) .hSet row) fun h ↦
  Sampler.take .cm U fun cm ↦
  Sampler.take .cBot (.iid (Pos κ) .ell row) fun cb ↦
  Sampler.take .c0 row fun c0 ↦
  Sampler.take .cin (.iid (Pos κ) .ell table) fun cin ↦
  Sampler.last .caut (.iid (BitPos D) .kSet table) fun caut ↦
    (⟨b, h, caut, cb, cin, c0, cm⟩ : CTt (Dk κ) κ)

private theorem decInput_eq (t : ℕ) (a : DecInput t) :
    (decModel t).input a = encodeTuple [given (t + 1), skWord (Dk (t + 1)) a.1 a.2.1,
      Growing.tableWord Growing.width_pos (t + 1) a.2.2.1, ctWord (Dk (t + 1)) a.2.2.2] := by
  dsimp only [Model.input, decModel, Arguments.encode, List.map]

def decPage : Page explut 0 where
  algorithm := "dec"
  start := .positive
  model := decModel
  inhabited t := by
    obtain ⟨r, _⟩ := (setupDraw (t + 1) ()).run.support_nonempty
    obtain ⟨ct, _⟩ := (simDraw (t + 1) []).run.support_nonempty
    exact ⟨(setup r).1, 0, sampleTable t, ct⟩
  law := .closed decDraw (by
    intro t arg
    change (prog (t + 1) "dec").run ((decModel t).input arg) = _
    rw [decInput_eq, decSpec, decDraw, Sampler.run, PMF.pure_map]
    simp only [Model.output, decModel, decEval, program])
  stable t := by
    dsimp only [Model.layout, decModel, Arguments.formulas, List.map, Function.comp_apply, Argument.formula]
    exact decStable (Dk (t + 1)) (Dk (0 + 1)) (t + 1) (0 + 1)
      [.binary .equal (.atom .skF) (.binary .pair (.atom .mpk) (.atom .kF)), .atom .F, .atom .ct]
  valid := by decide +kernel

abbrev simModel (κ : ℕ) : Model where
  Input := List Bool
  Draw := CTt (Dk κ) κ
  ctx := ciphertext (Dk κ) κ []
  Result := CTParts (Dk κ) κ
  arguments := .bare .omega id
  bind _ ct := (ct.cm, ct.c0, ct.cin, ct.caut, ct.cinBot, ct.h, ct.b, ())
  body := returnCT (Dk κ) κ []
  pack := packParts (Dk κ) κ

private theorem simStable (D E : Dims) (k l : ℕ) (args : List Formula) :
    shape (returnCT D k []) args = shape (returnCT E l []) args := rfl

theorem simDraw_eq (κ : ℕ) (x : List Bool) :
    (simDraw κ x).run = ctUU (Dk κ) κ (Samplers.unifRingLaw (Dk κ)) := by
  simp only [simDraw, Sampler.run, Source.law, ringSource, ctUU, fam]

def simPage : Page explut 0 where
  algorithm := "Sim"
  model := simModel
  inhabited _ := ⟨[]⟩
  law := .closed simDraw (by
    intro κ arg
    change (prog κ "Sim").run arg = _
    rw [simSpec, simDraw_eq]
    rfl)
  stable κ := simStable (Dk κ) (Dk 0) κ 0 ((simModel 0).arguments.formulas)
  valid := by decide +kernel

/-- Size reductions in the construction, checked against the same circuit and ring as the pages. -/
def parameters : Header explut :=
  .fixed .w "S" (by decide +kernel) (by
    intro κ
    change envG Sw κ "S" = envG Sw 0 "S" ∧ 0 < envG Sw κ "S"
    rw [env_S, env_S]
    exact ⟨rfl, Growing.width_pos⟩) <|
  .bind .addr (.size "b" (by decide +kernel)) (.clog (.mul (.nat 256) (.var .w))) (by
    intro κ
    change envG Sw κ "b" = Nat.clog 2 (256 * envG Sw κ "S")
    rw [Nat.mul_comm, env_b]) <|
  .bind .tableWidth (.size "W" (by decide +kernel)) (.pow (.nat 2) (.var .addr))
    (by intro κ; exact env_W Sw κ) <|
  .bind .unit (.size "u" (by decide +kernel))
    (.mul (.add (.var .addr) (.nat 16)) (.add (.var .kappa) .one)) (by intro κ; exact env_u Sw κ) <|
  .bind .exponent (.size "e" (by decide +kernel))
    (.add (.add (.var .addr) .one) (.mul (.nat 4) (.clog (.add (.var .kappa) .one))))
    (by intro κ; exact env_e Sw κ) <|
  .bind .ringDegree (.size "N" (by decide +kernel)) (.pow (.nat 2) (.var .exponent))
    (by intro κ; exact env_N Sw κ) <|
  .bind .parameterK (.size "K" (by decide +kernel)) (.mul (.nat 1024) (.pow (.var .unit) (.nat 2)))
    (by
      intro κ
      change envG Sw κ "K" = 1024 * envG Sw κ "u" ^ 2
      rw [env_K, sq, Nat.mul_assoc]) <|
  .bind .parameterQ (.derived fun κ ↦ (Dk κ).q)
    (.sub (.pow (.nat 2) (.var .parameterK)) .one) (by
      intro κ
      change (Dk κ).q = 2 ^ envG Sw κ "K" - 1
      rw [envD_K]) <|
  .bind .tau (.derived fun κ ↦ (setting (Dk κ)).τ) (.var .parameterK)
    (by intro κ; exact (envD_K Sw κ).symm) <|
  .bind .mBar (.size "mb" (by decide +kernel))
    (.add (.mul (.mul (.nat 3) (.var .ringDegree)) (.var .parameterK)) (.mul (.nat 408) (.var .unit)))
    (by
      intro κ
      change envG Sw κ "mb" = 3 * envG Sw κ "N" * envG Sw κ "K" + 408 * envG Sw κ "u"
      rw [env_mb, Nat.mul_assoc]) <|
  .bind .mB (.derived fun κ ↦ Fintype.card (BCol (Wb (Dk κ)) (setting (Dk κ)).τ))
    (.add (.var .mBar) (.var .tau)) (by
      intro κ
      change Fintype.card (BCol (Wb (Dk κ)) (setting (Dk κ)).τ) =
        envG Sw κ "mb" + (setting (Dk κ)).τ
      rw [envD_mb, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]) <|
  .bind .ell (.derived fun κ ↦ Fintype.card (Pos κ)) (.var .kappa)
    (by intro κ; exact Fintype.card_fin κ) .done

def book : Book explut 0 :=
  .equations parameters (by decide +kernel) [setupPage, encPage, keyPage, decPage, simPage] rfl

end
end AdvancedCryptography.ExpLUT.Arch.Paper
