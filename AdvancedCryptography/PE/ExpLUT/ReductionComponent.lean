import PE.ExpLUT.Reduction
import PE.ExpLUT.GameChain
import PE.ExpLUT.SimKeys
import PE.ExpLUT.Words
import PE.ExpLUT.Predicate
import PE.ExpLUT.Regime.Bridge
import PE.GrowingBranchingProgram

/-!
# The reduction Components of the attribute-hiding reduction, and the reduction's view

The reduction (`PE.ExpLUT.ReductionCircuit`) runs the adversary's circuit inside its own and answers
its three channels from a circular Ring-LWE instance, as the experiment `gameV` with the secret
`red` does (`PE.ExpLUT.GameHybrid`, `PE.ExpLUT.Reduction`). Its own code
(`PE.ExpLUT.ReductionOwn`) calls the Components of the scheme (`PE.ExpLUT.Component`), the standard logic
operations, and the three Components of this file. All follow the conventions of `PE.ExpLUT.Component`
and `ParseInst` checks its redundant layout parameters against the decoded dimensions.

| Component | params | inputs | outputs | rand |
| --- | --- | --- | --- | --- |
| `DecodeAttr` | `k L W` | `q : L × 1`, `ql : 1 × W` | `ok : 1 × 1`, `xb : k × 8` | 0 |
| `ParseInst` | `S k Nx W nb nh N K` | `x : Nx × 1`, `xl : 1 × W` | `aB vB : nb × K`, `ad vd : N × K`, `aH vH : nh × K` | 0 |
| `BPRun` | `S b T k` | `tab : T 2^b × b`, `xb : k × 8` | `z : T + 1 × b`, `u : T × b`, `out : 1 × 1` | 0 |

* `DecodeAttr`: the query word `w` (the first `ql` of the `L` bits `q`) decodes as an attribute of
  `k` bytes exactly when it has `8 k` bits; `xb` are its bytes (`Growing.encAttribute`).
* `ParseInst`: the instance word (the first `xl` of the `Nx` bits `x`) read with
  `Bridge.decode` at `dims S k`, as the coefficients of its ring elements (`instCoefs`).
* `BPRun`: the run of a layered program of width `S` given by its tables (as `TableParse`
  outputs them) on the attribute bytes: the states, the table addresses and the output bit
  (`bpStates`).

The file also defines the reduction's view from its coins (`selView`, `redView`), the
enumerations of its coin blocks, and one try of box rejection with the simulated trapdoor
(`keyTry`), which the own code computes.
-/

noncomputable section

set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Dim Arch
open AdvancedCryptography.PE.BranchingProgram

/-! ### Enumerations and coin blocks -/

/-- The pairs of two lists, the first index outer. -/
def prodL {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a => l₂.map (a, ·)

/-- The block of `n` coins at the offset `off`. -/
def blk (cs : List Bool) (off n : ℕ) : List Bool := (cs.drop off).take n

/-- A family read from consecutive blocks of `k` coins, in the order of the list `l`. -/
def famOf {ι α : Type} [DecidableEq ι] (l : List ι) (k : ℕ) (g : List Bool → α)
    (cs : List Bool) : ι → α :=
  fun i => g (blk cs (l.idxOf i * k) k)

/-- The first `k` of the `L` bits of a query region. -/
def qword (L : ℕ) (q : List ℕ) (k : ℕ) : List Bool := (natsToBits (fit L q)).take k

section Enum

variable (D : Dims) (κ : ℕ)

/-- The digit indices `(r, j, i)`, in the order of the digit tensors of the words (`cdL`, `adL`):
`j` outer, then `r`, then `i`. -/
def digs : List (Dig (setting D).τ) :=
  (prodL (cols (setting D).τ) (prodL (fins 2) (fins (setting D).τ))).map
    fun p => (p.2.1, p.1, p.2.2)

/-- The coordinates of the second rows of the helpers. -/
def hcoords : List (Jh D × Col (setting D).τ) := prodL (jhs D) (cols (setting D).τ)

/-- The coordinates of the flooding errors of `c^aut`. -/
def eautL : List (Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) :=
  prodL (fins (setting D).b) (prodL (digs D) (cols (setting D).τ))

/-- The coordinates of the flooding errors of the bottom rows of `C^in`. -/
def einL : List (Pos κ × Col (setting D).τ) := prodL (fins κ) (cols (setting D).τ)

/-- The coordinates of the flooding errors of `c^in`. -/
def edinL : List (Pos κ × Dig (setting D).τ × Col (setting D).τ) :=
  prodL (fins κ) (prodL (digs D) (cols (setting D).τ))

/-- The programming indices, in the order of `PrI`. -/
def prL : List (PrI (setting D) (Pos κ)) :=
  (einL D κ).map Sum.inl ++ (cols (setting D).τ).map (fun c => Sum.inr (Sum.inl c)) ++
    (edinL D κ).map (fun p => Sum.inr (Sum.inr (Sum.inl p))) ++
    (eautL D).map (fun p => Sum.inr (Sum.inr (Sum.inr p)))

/-- The coordinates of a key proposal, in the order of the circuit's `SampleBox` calls: for each
`i < W` the `m̄` coordinates `(i, w)`, then the coordinates `(i, j, c)`, then the last ones. -/
def piL : List (Samplers.PI D) :=
  (prodL (fins (setting D).E.W) (fins D.mb)).map Sum.inl ++
    (prodL (fins (setting D).E.W) (prodL (jhs D) (cols (setting D).τ))).map
      (fun p => Sum.inr (Sum.inl p)) ++
    (cols (setting D).τ).map (fun c => Sum.inr (Sum.inr c))

end Enum

/-! ### The reduction's view from its coins -/

section View

variable (D : Dims) (κ : ℕ)

/-- The coins of one ring element drawn with `unifRing`. -/
def rb : ℕ := D.N * D.K

/-- The offsets of the parts of the selection coins, for `f` flooding bits per coefficient. -/
def offH : ℕ := (bcols D).length * rb D
def offD : ℕ := offH D + (hcoords D).length * rb D
def offEa (_f : ℕ) : ℕ := offD D + rb D
def offEi (f : ℕ) : ℕ := offEa D f + (eautL D).length * (D.N * f)
def offEd (f : ℕ) : ℕ := offEi D f + (einL D κ).length * (D.N * f)
def offE0 (f : ℕ) : ℕ := offEd D κ f + (edinL D κ).length * (D.N * f)
def offZ (f : ℕ) : ℕ := offE0 D κ f + (cols (setting D).τ).length * (D.N * f)

/-- **The number of selection coins.** -/
def selN (f : ℕ) : ℕ := offZ D κ f + (prL D κ).length * D.mb

/-- **The reduction's own coins of the selection**, read from `cs`: `B⁽²⁾`, `H⁽²⁾`, `d₂` (with
`unifRing`), the flooding errors (with `floodRingOf f`) and the programming bits. -/
def selView (f : ℕ) (cs : List Bool) :
    (BCol (Wb D) (setting D).τ → Rg D) × (Jh D → Col (setting D).τ → Rg D) × Rg D ×
      FloodV (setting D) (Pos κ) × (PrI (setting D) (Pos κ) → Wb D → Bool) :=
  let B2 := famOf (bcols D) (rb D) (Samplers.unifRing D) cs
  let H2 := famOf (hcoords D) (rb D) (Samplers.unifRing D) (cs.drop (offH D))
  let d2 := Samplers.unifRing D (blk cs (offD D) (rb D))
  let fr := Samplers.floodRingOf D f
  let eaut := famOf (eautL D) (D.N * f) fr (cs.drop (offEa D f))
  let ein := famOf (einL D κ) (D.N * f) fr (cs.drop (offEi D f))
  let edin := famOf (edinL D κ) (D.N * f) fr (cs.drop (offEd D κ f))
  let e0 := famOf (cols (setting D).τ) (D.N * f) fr (cs.drop (offE0 D κ f))
  let zrs := cs.drop (offZ D κ f)
  (B2, fun k c => H2 (k, c), d2,
    ((fun t d c => eaut (t, d, c)), (fun t c => ein (t, c)), (fun t d c => edin (t, d, c)), e0),
    fun i w => zrs.getD ((prL D κ).idxOf i * D.mb + w.val) false)

/-- **The reduction's view** `(mpk, ct₀)` from the instance, the attribute and its coins: the view
`view2` of H2 at `redPub`, `redCore` (as `red` draws it, with the coins read by `selView`). -/
noncomputable def redView (w f : ℕ) (inst : CircInst (setting D) (Wb D) (Jh D)) (x : Pos κ → ℕ)
    (cs : List Bool) : MPKt D κ × CTt D κ :=
  let v := selView D κ f cs
  view2 (helperMap D) w (redPub inst v.1 v.2.1 v.2.2.1) x v.2.2.2.2
    (redCore inst v.1 v.2.1 v.2.2.1) v.2.2.2.1

end View

/-! ### The reduction's key -/

section Key

variable (S κ : ℕ)

/-- A key proposal from `R` coins: every coordinate `boxRing` of `N · B` coins. -/
def proposal (B : ℕ) (cs : List Bool) : Samplers.PI (dims S κ) → Rg (dims S κ) :=
  famOf (piL (dims S κ)) ((dims S κ).N * B) (Samplers.boxRing (dims S κ) B) cs

/-- **One try of box rejection with the simulated trapdoor** (`boxSample`'s step at the proposal
`p`): the trapdoor `T_sim = simTrap (simKey …)` of the view `(mpk, ct₀)`, the attribute `x` and the
programming `zr`. -/
noncomputable def keyTry (mpk : MPKt (dims S κ) κ) (ct : CTt (dims S κ) κ) (x : Pos κ → ℕ)
    (zr : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) :
    Option ((Samplers.PI (dims S κ) → Rg (dims S κ)) × (Samplers.ZI (dims S κ) → Rg (dims S κ))) :=
  let M := helperMap (dims S κ)
  let T := simTrap M mpk F (simKey M mpk F ct x (progOf zr))
  let z := Samplers.dec S κ (keyTarget mpk - pubShort M mpk F p)
  if p - T z ∈ Samplers.Small S κ then some (p - T z, z) else none

end Key

/-! ### Attributes and table words -/

/-- The bytes of an attribute word of `k` bytes. -/
def bytesOf (k : ℕ) (w : List Bool) : List ℕ := (List.range k).map fun i => ofBits (blk w (8 * i) 8)

/-- The attribute of the bytes `xb`. -/
def attrOfBytes (k : ℕ) (xb : List ℕ) : Growing.Attribute k :=
  fun i => ⟨xb.getD i 0 % 2 ^ w8.bits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-! ### The Components -/

/-- `DecodeAttr⟨k, L, W⟩`: whether the query word is the word of an attribute of `k` bytes, and its
bytes. -/
def DecodeAttr : Component where
  name := "DecodeAttr"
  params := ["k", "L", "W"]
  inputs := [pt "q" "L" 1, pt "ql" 1 "W"]
  outputs := [pt "ok" 1 1, pt "xb" "k" 8]
  meaning ps xs _ :=
    let k := par ps 0; let L := par ps 1
    let w := qword L (port xs 0) (elem xs 1)
    [[(decide (w.length = 8 * k)).toNat], bytesOf k w]

/-- The coefficients of the instance `inst`, in the layout of `ParseInst`: `aB`, `vB` (in the
order of `bcols`), `ad`, `vd`, `aH`, `vH` (in the order `(k, c)` of `jhs` and `cols`). -/
noncomputable def instCoefs (D : Dims) (inst : CircInst (setting D) (Wb D) (Jh D)) : List (List ℕ) :=
  let hl := fun (f : Jh D → Col (setting D).τ → Rg D) =>
    (jhs D).flatMap fun k => (cols (setting D).τ).flatMap fun c => coefsOf D (f k c)
  [(bcols D).flatMap (fun c => coefsOf D (inst.aB c)), (bcols D).flatMap (fun c => coefsOf D (inst.vB c)),
    coefsOf D inst.ad, coefsOf D inst.vd, hl inst.aH, hl inst.vH]

/-- `ParseInst⟨S, k, Nx, W, nb, nh, N, K⟩`: the instance word (the first `xl` of the `Nx` bits `x`) read
with `Bridge.decode` at the dimensions `dims S k`, as the ring elements `aB`, `vB` (`nb = (m̄ + K) N`
coefficients each), `ad`, `vd` (`N` each), `aH`, `vH` (`nh = 2b · 2K · N` each) of `instCoefs`.
The port counts and coefficient width must match the dimensions at the given parameters. -/
noncomputable def ParseInst : Component where
  name := "ParseInst"
  params := ["S", "k", "Nx", "W", "nb", "nh", "N", "K"]
  inputs := [pt "x" "Nx" 1, pt "xl" 1 "W"]
  outputs := [pt "aB" "nb" "K", pt "vB" "nb" "K", pt "ad" "N" "K", pt "vd" "N" "K",
    pt "aH" "nh" "K", pt "vH" "nh" "K"]
  require ps _ :=
    let D := dims (par ps 0) (par ps 1)
    decide (par ps 4 = (D.mb + D.K) * D.N ∧ par ps 5 = 2 * D.b * (2 * D.K) * D.N ∧
      par ps 6 = D.N ∧ par ps 7 = D.K)
  meaning ps xs _ :=
    let S := par ps 0; let k := par ps 1; let Nx := par ps 2
    instCoefs (dims S k) (Bridge.decode (dims S k) (qword Nx (port xs 0) (elem xs 1)))

/-- The states `z_0, …, z_T` of a layered program of width `S` given by its tables `tab`
(`tab_{i 2^b + u}`, as `TableParse` outputs them) on the attribute bytes `xb`:
`z_0 = 0`, `z_{i+1} = tab_{i 2^b + (z_i + S x_i) mod 2^b} mod 2^b`. -/
def bpStates (S b : ℕ) (tab xb : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tab.getD (i * 2 ^ b + (bpStates S b tab xb i + S * xb.getD i 0) % 2 ^ b) 0 % 2 ^ b

/-- `BPRun⟨S, b, T, k⟩`: the run of the layered program of the tables `tab` (`T` steps of `2^b`
entries) on the attribute bytes `xb`: the states `z_i` (`i ≤ T`), the table addresses
`u_i = (z_i + S x_i) mod 2^b` (`i < T`), and the output bit `z_T ≠ 0`. -/
def BPRun : Component where
  name := "BPRun"
  params := ["S", "b", "T", "k"]
  inputs := [pt "tab" (.mul "T" (.pow2 "b")) "b", pt "xb" "k" 8]
  outputs := [pt "z" (.add "T" 1) "b", pt "u" "T" "b", pt "out" 1 1]
  meaning ps xs _ :=
    let S := par ps 0; let b := par ps 1; let T := par ps 2
    let z := bpStates S b (port xs 0) (port xs 1)
    [(List.range (T + 1)).map z,
      (List.range T).map fun i => (z i + S * (port xs 1).getD i 0) % 2 ^ b,
      [(decide (z T ≠ 0)).toNat]]

end AdvancedCryptography.ExpLUT.Red

end
