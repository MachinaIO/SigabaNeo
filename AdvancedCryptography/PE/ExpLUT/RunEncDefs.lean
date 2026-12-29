import PE.ExpLUT.RunLaw

/-!
# The computation of `enc`, as functions of ring elements

The algorithm `enc` of the circuit (`PE.ExpLUT.Circuit`) at the dimensions `D`, written as plain
functions on the contents of its buffers of ring elements: a buffer of `n` ring elements is a
function `ℕ → Rg D` (only its values below `n` matter), and a write of `n` elements from position
`o` is `upd f o n g`.

* `ctFinal`: the ciphertext buffer at the end of `enc`, from the public key `mp` (ring element `r`
  of the key word), the attribute bytes `xv`, the message bit `μ`, the secret `s` (element `0` of
  `sv`; element `1` is `1`) and the sampled errors: the lists `L1, …, L6` drawn into the seven
  blocks of the ciphertext buffer (`b`, `h`, `c^aut`, `cinBot`, `c^in`, `c₀`) and `em` (`c_m`).
  It follows the circuit node by node: `ct0` (the samples), `ctB` (`b = s B + e_b`), `step1` (the
  helpers), `step2` (the digit encodings of `C_{g_t}`), `step3` (the attribute ciphertexts and
  their digit encodings), `tail` (`c₀` and `c_m`).
* `EncRunLaw`: the law of the run of `enc` from its coins, in these terms (proved from the circuit);
  `EncMath`: the same law is `encLaw` (proved from the scheme).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-- `f` with `g 0, …, g (n − 1)` written at `o, …, o + n − 1`. -/
def upd {α : Type*} (f : ℕ → α) (o n : ℕ) (g : ℕ → α) : ℕ → α :=
  fun r => if o ≤ r ∧ r < o + n then g (r - o) else f r

variable (D : Dims) (κ : ℕ)

/-! ### The layout (the sizes of the circuit at `D`) -/

abbrev C2 : ℕ := 2 * D.K
abbrev M4 : ℕ := 4 * D.K
abbrev G4 : ℕ := 4 * D.K * D.K
abbrev CD : ℕ := 8 * D.K * D.K * D.K
abbrev AD : ℕ := 16 * D.K * D.K * D.K
abbrev J2 : ℕ := 2 * D.b
abbrev BC : ℕ := D.mb + D.K
abbrev oH : ℕ := 2 * BC D
abbrev oa : ℕ := oH D + J2 D * M4 D
abbrev oA0 : ℕ := oa D + κ * C2 D
abbrev oAin : ℕ := oA0 D κ + M4 D
abbrev oAaut : ℕ := oAin D κ + κ * AD D
abbrev od : ℕ := oAaut D κ + D.b * AD D
abbrev P : ℕ := od D κ + 2
abbrev ch : ℕ := BC D
abbrev cca : ℕ := ch D + J2 D * C2 D
abbrev ccb : ℕ := cca D + D.b * CD D
abbrev cci : ℕ := ccb D + κ * C2 D
abbrev cc0 : ℕ := cci D κ + κ * CD D
abbrev ccm : ℕ := cc0 D κ + C2 D
abbrev Cc : ℕ := ccm D κ + 1

/-! ### The computation -/

section Comp

variable (w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (μ : Bool) (s : Rg D)

/-- The buffer `one`. -/
def oneF : ℕ → Rg D := fun _ => 1

/-- The buffer `sv = (s, 1)`. -/
def svF : ℕ → Rg D := fun r => if r = 0 then s else 1

/-- The buffer `sw = (σ_{g^e}(s), 1)`. -/
def swF (e : ℕ) : ℕ → Rg D := fun r => if r = 0 then sigmaE D.N D.K (2 ^ D.b) e s else 1

/-- `ScaleG⟨m⟩(u, x)`: `q ↦ u_{q / 2K} x_{(q mod 2K) / K} g_{q mod K}`. -/
def scaleGF (u x : ℕ → Rg D) : ℕ → Rg D :=
  fun q => u (q / (2 * D.K)) * x (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)

/-- `VecMat⟨m, n⟩(x, M)` with `M` at offset `o` of `mp`: `c ↦ Σ_{a<m} x_a M_{a n + c}`. -/
def vecMatF (m n : ℕ) (x : ℕ → Rg D) (o : ℕ) : ℕ → Rg D :=
  fun c => ∑ a ∈ Finset.range m, x a * mp (o + (a * n + c))

/-- `GInvT⟨C2⟩(M)`: `q ↦ d_{q mod K}(M_{((q mod 2K) / K) C2 + q / 2K})`. -/
def ginvF (M : ℕ → Rg D) : ℕ → Rg D :=
  fun q => binaryDigit (M (q % (2 * D.K) / D.K * C2 D + q / (2 * D.K))) (q % D.K)

/-- The samples in the ciphertext buffer, in the order of the blocks. -/
def ct0 (L1 L2 L3 L4 L5 L6 : List (Rg D)) (em : Rg D) : ℕ → Rg D :=
  fun r =>
    if r < ch D then L1.getD r 0
    else if r < cca D then L2.getD (r - ch D) 0
    else if r < ccb D then L3.getD (r - cca D) 0
    else if r < cci D κ then L4.getD (r - ccb D) 0
    else if r < cc0 D κ then L5.getD (r - cci D κ) 0
    else if r < ccm D κ then L6.getD (r - cc0 D κ) 0
    else em

/-- `b = s B + e_b`: `ct ← RAdd(VecMat⟨2, BC⟩(sv, mpk), ct)`. -/
def ctB (ct : ℕ → Rg D) : ℕ → Rg D :=
  upd ct 0 (BC D) fun c => vecMatF D mp 2 (BC D) (svF D s) 0 c + ct c

/-- The helper `h_{2t + neg}` (exponent `expOf W (2^t) neg`), written into `ct`. -/
def helperRow (t neg : ℕ) (ct : ℕ → Rg D) : ℕ → Rg D :=
  let k := 2 * t + neg
  let sw := swF D s (expOf (2 ^ D.b) (2 ^ t) neg)
  let g2 := scaleGF D (oneF D) sw
  let x1 := vecMatF D mp 2 (C2 D) (svF D s) (oH D + k * M4 D)
  upd ct (ch D + k * C2 D) (C2 D) fun c => (x1 c - g2 c) + ct (ch D + k * C2 D + c)

/-- One round of the first loop (`t < b`): the helpers `h_{2t}` and `h_{2t+1}`. -/
def step1 (t : ℕ) (ct : ℕ → Rg D) : ℕ → Rg D :=
  helperRow D mp s t 1 (helperRow D mp s t 0 ct)

/-- One round of the second loop (`t < b`): the digit encodings of `C_{g_t}`. -/
def step2 (t : ℕ) (ct : ℕ → Rg D) : ℕ → Rg D :=
  let e := 2 ^ t
  let sw := swF D s e
  let Gc0 : ℕ → Rg D := fun r => sigmaE D.N D.K (2 ^ D.b) e (mp (oH D + (2 * t + 1) * M4 D + r))
  let x1 : ℕ → Rg D := fun c => sigmaE D.N D.K (2 ^ D.b) e (ct (ch D + (2 * t + 1) * C2 D + c))
  let Gc := upd Gc0 (C2 D) (C2 D) fun c => Gc0 (C2 D + c) - x1 c
  let VA := ginvF D Gc
  let big := vecMatF D mp 2 (CD D) sw (oAaut D κ + t * AD D)
  let big2 := scaleGF D VA sw
  upd ct (cca D + t * CD D) (CD D) fun c => (big c - big2 c) + ct (cca D + t * CD D + c)

/-- One round of the third loop (`t < κ`): the bottom row of `C^in_t` and its digit encodings. -/
def step3 (t : ℕ) (ct : ℕ → Rg D) : ℕ → Rg D :=
  let r1 : Rg D := monoX D.N ^ (w * xv t)
  let g2 := scaleGF D (fun _ => r1) (svF D s)
  let x1 := vecMatF D mp 1 (C2 D) (svF D s) (oa D + t * C2 D)
  let ctA := upd ct (ccb D + t * C2 D) (C2 D) fun c => (g2 c - x1 c) + ct (ccb D + t * C2 D + c)
  let Cm : ℕ → Rg D := fun r =>
    if r < C2 D then mp (oa D + t * C2 D + r) else ctA (ccb D + t * C2 D + (r - C2 D))
  let VA := ginvF D Cm
  let big := vecMatF D mp 2 (CD D) (svF D s) (oAin D κ + t * AD D)
  let big2 := scaleGF D VA (svF D s)
  upd ctA (cci D κ + t * CD D) (CD D) fun c => (big c - big2 c) + ctA (cci D κ + t * CD D + c)

/-- The end: `c₀ = s A₀ − s G + e₀` and `c_m = s dᵀ + e_m + μ 2^{K−1}`. -/
def tail (ct : ℕ → Rg D) : ℕ → Rg D :=
  let x1 := vecMatF D mp 2 (C2 D) (svF D s) (oA0 D κ)
  let g2 := scaleGF D (oneF D) (svF D s)
  let ctC := upd ct (cc0 D κ) (C2 D) fun c => (x1 c - g2 c) + ct (cc0 D κ + c)
  let r1 := vecMatF D mp 2 1 (svF D s) (od D κ) 0 + ctC (ccm D κ)
  let acc : Rg D := if μ then algebraMap (ZMod D.q) (Rg D) (2 ^ (D.K - 1)) else 0
  upd ctC (ccm D κ) 1 fun _ => r1 + acc

/-- **The ciphertext buffer at the end of `enc`.** -/
def ctFinal (L1 L2 L3 L4 L5 L6 : List (Rg D)) (em : Rg D) : ℕ → Rg D :=
  tail D κ mp μ s <|
    (List.range κ).foldl (fun ct t => step3 D κ w mp xv s t ct)
      ((List.range D.b).foldl (fun ct t => step2 D κ mp s t ct)
        ((List.range D.b).foldl (fun ct t => step1 D mp s t ct)
          (ctB D mp s (ct0 D κ L1 L2 L3 L4 L5 L6 em))))

end Comp

/-! ### The contract between the run and the scheme -/

/-- `n` ring elements from blocks of `c` coins each, by a ring-valued sampler. -/
def blocksOf (n c : ℕ) (f : List Bool → Rg D) (cs : List Bool) : List (Rg D) :=
  (List.range n).map fun r => f (Samplers.block (D.N * c) cs r)

/-- The output word of `enc` from its coins, at the width `S` and `D = dims S κ`. -/
noncomputable def encOut (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool)
    (c0 c1 c2 c3 c4 c5 c6 c7 : List Bool) : List Bool :=
  let D := dims S κ
  let η := Samplers.eta S κ
  let fl := floodBits S κ
  let cbd := Samplers.cbdRing D η
  let fld := Samplers.floodRingOf D fl
  encodeTuple [ringsWord D ((List.range (Cc D κ)).map (ctFinal D κ S
    (fun r => (mpkList mpk).getD r 0) (fun t => if h : t < κ then (x ⟨t, h⟩).val else 0) μ
    (cbd (Samplers.block (D.N * (η + η)) c0 0))
    (blocksOf D (BC D) (η + η) cbd c1) (blocksOf D (J2 D * C2 D) (η + η) cbd c2)
    (blocksOf D (D.b * CD D) fl fld c3) (blocksOf D (κ * C2 D) fl fld c4)
    (blocksOf D (κ * CD D) fl fld c5) (blocksOf D (C2 D) fl fld c6)
    (cbd (Samplers.block (D.N * (η + η)) c7 0))))]

/-- The law of `encOut` over its coins (the coins of the eight samplers of `enc`, in order). -/
noncomputable def encOutLaw (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ)
    (μ : Bool) : PMF (List Bool) :=
  let D := dims S κ
  let η := Samplers.eta S κ
  let fl := floodBits S κ
  (Samplers.coins (1 * (D.N * (η + η)))).bind fun c0 =>
  (Samplers.coins (BC D * (D.N * (η + η)))).bind fun c1 =>
  (Samplers.coins (J2 D * C2 D * (D.N * (η + η)))).bind fun c2 =>
  (Samplers.coins (D.b * CD D * (D.N * fl))).bind fun c3 =>
  (Samplers.coins (κ * C2 D * (D.N * fl))).bind fun c4 =>
  (Samplers.coins (κ * CD D * (D.N * fl))).bind fun c5 =>
  (Samplers.coins (C2 D * (D.N * fl))).bind fun c6 =>
  (Samplers.coins (1 * (D.N * (η + η)))).map fun c7 =>
    encOut S κ mpk x μ c0 c1 c2 c3 c4 c5 c6 c7

/-- **The run of `enc`** has the law `encOutLaw` (from the circuit). -/
def EncRunLaw : Prop :=
  ∀ (κ : ℕ) (mpk : MPKt (Dk κ) κ) (x : Growing.Attribute κ) (μ : Bool),
    (prog κ "enc").run (encodeTuple [given κ, mpkWord (Dk κ) mpk, Growing.encAttribute κ x, [μ]]) =
      encOutLaw Sw κ mpk x μ

/-- **`encOutLaw` is `encLaw`** (from the scheme), at any width `S`. -/
def EncMath : Prop :=
  ∀ (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool),
    encOutLaw S κ mpk x μ =
      (encLaw (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ) (Samplers.χs S κ)
          (Samplers.χe S κ) (Samplers.χfl S κ) (helperMap (dims S κ)) S (half (dims S κ)) mpk
          (Predicate.attr x) (msgR (dims S κ) μ)).map fun c =>
        encodeTuple [ctWord (dims S κ) c]

theorem encSpec_of (hrun : EncRunLaw) (hmath : EncMath) : EncSpec := by
  intro κ mpk x μ
  rw [hrun κ mpk x μ, hmath Sw κ mpk x μ]

end AdvancedCryptography.ExpLUT.Arch.EncRun
