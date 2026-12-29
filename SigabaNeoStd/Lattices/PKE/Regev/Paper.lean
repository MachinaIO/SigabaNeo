import SigabaNeoStd.Lattices.PKE.Regev.Run
import SigabaNeo.Trusted.Paper

/-! # The one-bit Regev construction as three typed calculations

Each draw includes the state returned by the shared oracle. The book quantifies over
arbitrary state types and implementations, just as the circuit's run theorems do.
-/

namespace SigabaNeo.Lattices.PKE.Regev.Paper

open SigabaNeo.Paper SigabaNeo.Lattices Cslib Matrix
open BitPKE (dim width rows noise)
open Regev.Math (Zq Vec Mat Cipher Coins)
noncomputable section

abbrev Secret (κ : ℕ) := Vec (dim κ) (width κ)
abbrev PublicRow (κ : ℕ) := Vec (rows κ) (width κ)
abbrev Table (κ : ℕ) := Mat (rows κ) (dim κ) (width κ)

/-- H reads the shared oracle's reply as an m by d matrix, one row at a time. -/
def matrixSource (κ : ℕ) {σ : Type} (oracle : OracleAt 2 σ) (state : σ) (seed : Word) :
    Source (.binary .app (.atom .matrixHash) (.atom .rho)) (Table κ × σ) :=
  .unpack (matOf (rows κ) (dim κ) (width κ)) (.query oracle state .rho seed)

theorem matrixSource_law (κ : ℕ) {σ : Type} (oracle : OracleAt 2 σ)
    (state : σ) (seed : Word) :
    (matrixSource κ oracle state seed).law =
      (oracle (0, seed) state).map fun reply ↦
        (matOf (rows κ) (dim κ) (width κ) reply.1, reply.2) := rfl

def keyScope (κ : ℕ) : Scope :=
  [(.rho, Word), (.A, Table κ), (.s, Secret κ), (.e, PublicRow κ)]

def keyBody (κ : ℕ) :
    Calculation (keyScope κ) ((Word × PublicRow κ) × Secret κ) :=
  .bind .b (.add (.matVec (.var .A) (.var .s)) (.var .e))
    (.both (.output .pk (.pair (.var .rho) (.var .b))) (.output .sk (.var .s)))

abbrev keyModel (κ : ℕ) : Model where
  Input := Unit
  Draw := Word × Table κ × Secret κ × PublicRow κ
  ctx := keyScope κ
  Result := (Word × PublicRow κ) × Secret κ
  arguments := .framed (input κ) []
  bind _ r := (r.1, r.2.1, r.2.2.1, r.2.2.2, ())
  body := keyBody κ
  pack out := encodeTuple [pkWord out.1.1 out.1.2, skWord out.2]

def keyDraw (κ : ℕ) (_ : Unit) {σ : Type} (oracle : OracleAt 2 σ) (state : σ) :=
  Sampler.take .rho (.uniform .seedSpace (Fin κ → Bool)) fun seed ↦
  Sampler.take .A (matrixSource κ oracle state (List.ofFn seed)) fun a ↦
  Sampler.take .s (.uniform .secretSpace (Secret κ)) fun secret ↦
  Sampler.last .e (.iid (Fin (rows κ)) .m
    (.named .etaLaw (ModuleLWE.coeffLaw (2 ^ width κ) (.cbd (noise κ))))) fun error ↦
      ((List.ofFn seed, a.1, secret, error), a.2)

def keyPage : Page regev 2 where
  algorithm := "KeyGen"
  model := keyModel
  inhabited _ := ⟨()⟩
  law := .interactive keyDraw (by
    intro κ arg σ O state
    change (prog κ "KeyGen").runWith O (encodeTuple [input κ]) state = _
    rw [keyGenSpec]
    simp only [keyDraw, Sampler.run, matrixSource_law, Source.law, seedLaw, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl)
  stable _ := rfl
  valid := by decide +kernel

abbrev Message (κ : ℕ) := {ρ : Word // ρ.length = κ} × PublicRow κ × Bool

def encScope (κ : ℕ) : Scope :=
  [(.rho, Word), (.A, Table κ), (.b, PublicRow κ), (.r, PublicRow κ),
    (.half, Zq (width κ)), (.mu, Zq (width κ))]

def encBody (κ : ℕ) : Calculation (encScope κ) (Cipher (dim κ) (width κ)) :=
  .bind .u (.matVec (.transpose (.var .A)) (.var .r)) <|
  .bind .res (.add (.dot (.var .b) (.var .r)) (.mul (.var .half) (.var .mu))) <|
  .output .ct (.pair (.var .u) (.var .res))

abbrev encModel (κ : ℕ) : Model where
  Input := Message κ
  Draw := Table κ × Coins (rows κ)
  ctx := encScope κ
  Result := Cipher (dim κ) (width κ)
  arguments := .framed (input κ)
    [(.pair .pk .rho .b, fun arg ↦ pkWord arg.1.val arg.2.1),
     (.name .mu, fun arg ↦ [arg.2.2])]
  bind arg draw := (arg.1.val, draw.1, arg.2.1,
    (fun i ↦ bitVal (draw.2 i)), ↑(2 ^ width κ / 2 : ℕ), bitVal arg.2.2, ())
  body := encBody κ
  pack ct := encodeTuple [ctWord ct]

def encDraw (κ : ℕ) (arg : Message κ) {σ : Type} (oracle : OracleAt 2 σ) (state : σ) :=
  Sampler.take .A (matrixSource κ oracle state arg.1.val) fun a ↦
  Sampler.last .r (.uniform .maskSpace (Coins (rows κ))) fun mask ↦
    ((a.1, mask), a.2)

theorem encOutput (κ : ℕ) (arg : Message κ) (A : Table κ) (mask : Coins (rows κ)) :
    (encModel κ).output arg (A, mask) =
      encodeTuple [ctWord (Regev.Math.encrypt (A, arg.2.1) arg.2.2 mask)] := by
  let q := 2 ^ width κ
  have h : (↑(q / 2 : ℕ) : ZMod q) * bitVal arg.2.2 = encodeBit q arg.2.2 := by
    cases arg.2.2 <;> simp [bitVal, encodeBit]
  unfold Regev.Math.encrypt Regev.Math.shift
  rw [← h]
  rfl

def encPage : Page regev 2 where
  algorithm := "Enc"
  model := encModel
  inhabited κ := ⟨⟨List.replicate κ false, List.length_replicate⟩, 0, false⟩
  law := .interactive encDraw (by
    intro κ arg σ O state
    let a : Message κ := arg
    change (prog κ "Enc").runWith O
      (encodeTuple [input κ, pkWord a.1.val a.2.1, [a.2.2]]) state = _
    rw [encSpec κ O state a.1.val a.2.1 a.2.2 a.1.property]
    simp only [encDraw, Sampler.run, matrixSource_law, Source.law, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def, encOutput]
    rfl)
  stable _ := rfl
  valid := by decide +kernel

def decScope (κ : ℕ) : Scope :=
  [(.s, Secret κ), (.u, Secret κ), (.res, Zq (width κ)),
    (.quarter, Zq (width κ)), (.msb, Zq (width κ) → Bool)]

def decBody (κ : ℕ) : Calculation (decScope κ) Bool :=
  .output .msg (.app (.var .msb)
    (.add (.sub (.var .res) (.dot (.var .s) (.var .u))) (.var .quarter)))

abbrev decModel (κ : ℕ) : Model where
  Input := Secret κ × Cipher (dim κ) (width κ)
  Draw := Unit
  ctx := decScope κ
  Result := Bool
  arguments := .framed (input κ)
    [(.alias .sk .s, fun arg ↦ skWord arg.1), (.pair .ct .u .res, fun arg ↦ ctWord arg.2)]
  bind arg _ := (arg.1, arg.2.1, arg.2.2, Regev.Math.quarter (width κ),
    (fun x : Zq (width κ) ↦ x.val.testBit (width κ - 1)), ())
  body := decBody κ
  pack bit := encodeTuple [[bit]]

def decDraw (κ : ℕ) (_ : (decModel κ).Input) {σ : Type} (_ : OracleAt 2 σ) (state : σ) :=
  Sampler.pure ((), state)

def decPage : Page regev 2 where
  algorithm := "Dec"
  model := decModel
  inhabited _ := ⟨0, 0, 0⟩
  law := .interactive decDraw (by
    intro κ arg σ O state
    let a : Secret κ × Cipher (dim κ) (width κ) := arg
    change (prog κ "Dec").runWith O (encodeTuple [input κ, skWord a.1, ctWord a.2]) state = _
    rw [decSpec]
    simp only [decDraw, Sampler.run, PMF.pure_map]
    rfl)
  stable _ := rfl
  valid := by decide +kernel

/-- Derive each displayed size from the circuit and the coefficient modulus from the game. -/
def parameters : Header regev :=
  .bind .dimension (.size "d" (by decide +kernel)) (.pow (.add (.var .kappa) .one) (.nat 3))
    (by intro κ; exact env_d κ) <|
  .bind .parameterK (.size "K" (by decide +kernel))
    (.add (.nat 20) (.mul (.nat 6) (.clog (.add (.var .kappa) (.nat 2)))))
    (by intro κ; exact (env_K κ).trans (width_eq κ)) <|
  .bind .parameterQ (.derived fun κ ↦ (BitPKE.parameters κ).q)
    (.pow (.nat 2) (.var .parameterK)) (by
      intro κ
      change (BitPKE.parameters κ).q = 2 ^ regev.sizeEnv κ "K"
      rw [env_K]
      rfl) <|
  .bind .m (.size "m" (by decide +kernel))
    (.add (.add (.mul (.add (.var .dimension) .one) (.var .parameterK)) (.var .kappa)) (.nat 8))
    (by
      intro κ
      change regev.sizeEnv κ "m" = (regev.sizeEnv κ "d" + 1) * regev.sizeEnv κ "K" + κ + 8
      rw [env_m, env_d, env_K]
      rfl) <|
  .bind .eta (.size "eta" (by decide +kernel)) (.add (.var .kappa) .one)
    (by intro κ; exact env_eta κ) .done

def book : Book regev 2 :=
  .equations parameters (by decide +kernel) [keyPage, encPage, decPage] rfl

end

end SigabaNeo.Lattices.PKE.Regev.Paper
