import PE.ExpLUT.Practical.Assumptions

/-! A fixed-policy Appendix B experiment. Both challenge attributes have
zero as their first symbol and differ at the last position. The one-step
predicate rejects exactly when the first symbol is zero. The message bit
also follows the challenge bit. The concrete profiles have ℓ ≥ 2 and
alphabet size ≥ 2. All matrices below use zero-based column numbers. -/
namespace AdvancedEncryption.ExpLUT.Practical.Compact
open SigabaNeo SigabaNeo.Lattices Cslib Cslib.Probability Turing.MultiTapeTM
noncomputable section

abbrev R (p : Params) := Poly p.n p.q
abbrev Big (p : Params) := Poly p.n p.Q
abbrev Mat (p : Params) := ℕ → ℕ → R p
abbrev ZRows (p : Params) := Fin (p.ell * (2 * p.tau)) → Fin p.mB → R p
abbrev Key (p : Params) := Fin p.keyLength → R p

def atD {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : ℕ) : α :=
  if h : i < n then v ⟨i,h⟩ else 0

def mono {m n : ℕ} (e : ℕ) (a : ZMod m) : Poly n m :=
  fun i => if i.val = e % n then (if e % (2*n) < n then a else -a) else 0

def step (b : ℕ) (x : ℤ) : ℤ :=
  let r := x % b
  if 2*r > b ∨ (2*r = b ∧ (x / b) % 2 = 1) then r - b else r

/-- Center each residue, then round each quotient to nearest even. -/
def digit (p : Params) (d : ℕ) (v : R p) : Fin p.n → ℤ := fun j =>
  let l := p.qPrimes[d / p.digitsPerLimb]?.getD 1
  let t := ((v j).val : ZMod l).valMinAbs
  step p.betaG ((fun x : ℤ => (x - step p.betaG x) / p.betaG)^[d % p.digitsPerLimb] t)

def dec (p : Params) (i : ℕ) (v : R p) : R p := fun j => digit p i v j

def gad (p : Params) (r j : ℕ) : R p :=
  if r = j / p.tau then mono 0 (crtWeight p (j % p.tau)) else 0

def group (p : Params) (e : ℕ) := p.generator ^ e % (2*p.n)

def dc (p : Params) (v : Big p) (d : ℕ) : R p :=
  let g : ZMod p.q := crtWeight p d
  down p (fun i => (g.valMinAbs : ZMod p.Q) * v i)

def product (p : Params) (A C : Mat p) : Mat p := fun r j =>
  ∑ i : Fin (2*p.tau), negacyclicMul (A r i)
    (dec p (i.val % p.tau) (C (i.val / p.tau) j))

structure Public (p : Params) where
  anchor : Anchor p
  init : Mat p
  H : ℕ → Mat p
  top : ℕ → ℕ → R p
  compressed : ℕ → ℕ → Big p
  messageRow : Fin 2 → R p

variable {p : Params}

def switchExponent (p : Params) (a : ℕ) : ℕ :=
  p.switchingExponents[a-p.ell]?.getD 0

def mask (p : Params) (a : ℕ) :=
  if a < p.ell then 1 else group p (switchExponent p a)

/-- Package a, column j, private digit d, compact column c. -/
def offset (p : Params) (a j d c : ℕ) :=
  ((a * (2*p.tau) + j) * p.tau + d) * 2 + c

/-- §6.1 public-row product and the remaining private-row contributions. -/
def mulPK (P : Public p) (a : ℕ) (A : Mat p) : Mat p := fun r j =>
  (∑ d : Fin p.tau, negacyclicMul (A r d) (dec p d (P.top a j))) +
  ∑ d : Fin p.tau, product p (fun u k =>
    dc p (P.compressed u (offset p a j d (k / p.tau))) (k % p.tau)) A r (p.tau+d.val)

/-- Evaluate the nonzero radix digits in ascending order of significance. -/
def branch (P : Public p) (A : Mat p) (e : ℕ) : Mat p :=
  (List.range p.r).foldl (fun B t =>
    let d := e / p.B^t % p.B
    if d = 0 then B else
      let k := group p (d * p.B^t)
      let a := p.ell + t*(p.B-1) + (d-1)
      product p (P.H k) (mulPK P a (fun u j => autCoeffs p.n k (B u j)))) A

def query (symbol : ℕ) : ℕ := if symbol = 0 then 1 else 0

def attr (p : Params) (b : Bool) (t : ℕ) :=
  if t+1 = p.ell then b.toNat else 0

/-- Admissibility for the one issued key. The reserved last symbol
is not read by this predicate. -/
theorem admissible (p : Params) (h : 2 ≤ p.ell) (ha : 2 ≤ p.alphabet) (b : Bool) :
    (∀ t, attr p b t < p.alphabet) ∧ query (attr p b 0) = 1 := by
  constructor
  · intro t
    unfold attr
    split
    · cases b <;> simp [Bool.toNat] <;> omega
    · omega
  · simp [attr, query, show 0 + 1 ≠ p.ell by omega]

/-- Lemma 8's final coefficient lookup for the fixed one-step predicate. -/
def evalPK (P : Public p) : Mat p := fun r j =>
  ∑ e : Fin p.W,
    let k := group p e
    let v : R p := ∑ u : Fin p.W,
      mono (k * (2*p.n-u.val)) ((query (u.val / p.w) : ZMod p.q) * (p.W : ZMod p.q)⁻¹)
    product p (branch P (mulPK P 0 P.init) e) (fun i l => negacyclicMul v (gad p i l)) r j

/-- Column blocks of Appendix B in order B, helpers, Dc, identity, A_F. -/
def system (P : Public p) : KeySystem p where
  target i := if i.val = 0 then P.messageRow 0 else 0
  matrix i c :=
    let h := p.helperIndices.length
    let m := 2*p.tau
    let j := c.val - p.W*p.mB
    let d := j - p.W*h*m
    let u := d - p.W*p.mc*p.tau
    if c.val < p.W*p.mB then
      if i.val = c.val / p.mB then
        autCoeffs p.n (group p i) (down p (atD (P.anchor 0) (c.val % p.mB))) else 0
    else if j < p.W*h*m then
      let a := j / (h*m)
      let k := p.helperIndices[j / m % h]?.getD 1
      (if i.val = a then autCoeffs p.n (group p a) (P.H k 0 (j%m)) else 0) -
      (if group p i = (group p a * k) % (2*p.n) then gad p 0 (j%m) else 0)
    else if d < p.W*p.mc*p.tau then
      if i.val = d / (p.mc*p.tau) then
        autCoeffs p.n (group p i) (dc p (atD (P.anchor 0) (d / p.tau % p.mc)) (d % p.tau))
      else 0
    else if u < p.W then (if i.val = u then mono 0 1 else 0)
    else if i.val = 0 then evalPK P 0 (u-p.W) else 0

def secret (p : Params) (s : Big p) : R p := fun j => (s j).valMinAbs

def symbol (p : Params) (b : Bool) (t : ℕ) : R p := mono (p.w * attr p b t) 1

def inputTop (b : Bool) (A : Anchor p) (Z : ZRows p) (j : Fin (p.ell*(2*p.tau))) : R p :=
  (∑ i, negacyclicMul (down p (A 0 i)) (Z j i)) +
    negacyclicMul (symbol p b (j.val / (2*p.tau))) (gad p 0 (j.val % (2*p.tau)))

def inputBase (b : Bool) (A : Anchor p) (s : Big p) (Z : ZRows p) : Inputs p := fun j =>
  let k := j.val % (2*p.tau)
  negacyclicMul (symbol p b (j.val / (2*p.tau)))
    (negacyclicMul (secret p s) (gad p 0 k) + gad p 1 k) -
    negacyclicMul (secret p s) (inputTop b A Z j)

def draw (m n rows cols : ℕ) (σ : ℚ) : PMF (Fin rows → Fin cols → Poly n m) :=
  sampleFun (sampleFun (sampleFun (noise m σ)))

/-- In the absence of benchmark values for the proof-only Z and R
widths, use the recorded trapdoor standard deviation for both. -/
def program (x : Instance) (b : Bool) (A : Anchor x.p) (s : Big x.p)
    (Z : ZRows x.p) (inputs : Inputs x.p) : PMF (Program x.p) := do
  let p := x.p
  let _ : NeZero p.q := ⟨x.qPositive.ne'⟩
  let m := 2*p.tau
  let h := p.helperIndices.length
  let sq := secret p s
  let D ← PMF.uniformOfFintype (Fin 2 → R p)
  let em ← sampleFun (noise p.q p.sigmaChi) (ι := Fin p.n)
  let cm := negacyclicMul sq (D 0) + D 1 + em + mono 0 (((p.q+1)/2 * b.toNat : ℕ) : ZMod p.q)
  let H ← PMF.uniformOfFintype (Fin 2 → Fin (h*m) → R p)
  let E ← sampleMat (noise p.q p.sigmaChi) (h*m) p.n
  let helper := fun t : Fin (h*m) =>
    let k := p.helperIndices[t.val/m]?.getD 1
    let j := t.val%m
    negacyclicMul sq (H 0 t) + H 1 t + E t -
      (negacyclicMul (autCoeffs p.n k sq) (gad p 0 j) + gad p 1 j)
  let base := fun k j => p.helperIndices.idxOf k * m + j
  let pubH : ℕ → Mat p := fun k r j => atD (if r = 0 then H 0 else H 1) (base k j)
  let top := fun a j => if a < p.ell then atD (inputTop b A Z) (a*m+j) else
    autCoeffs p.n (mask p a) (pubH (group p (p.W-switchExponent p a)) 0 j)
  let bot := fun a j => if a < p.ell then atD inputs (a*m+j) else
    let l := group p (p.W-switchExponent p a)
    autCoeffs p.n (mask p a) (pubH l 1 j - atD helper (base l j))
  let R₀ ← draw p.q p.n m p.mB p.sigmaT
  let U ← draw p.Q p.n (companions p) p.mc p.sigmaT
  let init := fun r (j : Fin m) =>
    ∑ i, negacyclicMul (down p (A r i)) (R₀ j i)
  let pubInit := fun (r : Fin 2) (j : Fin m) => init r j + gad p r j
  let pkg := fun (t : Fin (companions p)) => t.val / 2 / p.tau / m
  let idx := fun t => mask p (pkg t)
  let compact := fun r (t : Fin (companions p)) =>
    ∑ i : Fin p.mc, negacyclicMul (autCoeffs p.n (idx t) (atD (A r) i)) (U t i)
  let pubCompact := fun (r : Fin 2) (t : Fin (companions p)) =>
    let y := bot (pkg t) (t.val / 2 / p.tau % m)
    compact r t + if r.val = t.val%2 then
      fun j => (p.p : ZMod p.Q) * (digit p (t.val / 2 % p.tau) y j : ZMod p.Q) else 0
  let P : Public p := {
    anchor := A
    init := fun r j => atD (pubInit (if r = 0 then 0 else 1)) j
    H := pubH
    top := top
    compressed := fun r j => atD (pubCompact (if r = 0 then 0 else 1)) j
    messageRow := D }
  let view := frame (ModuleLWE.encodeSecret D) <|
    frame (ModuleLWE.encodeSecret (fun _ : Fin 1 => cm)) <|
    frame (ModuleLWE.encodeSecret (H 0)) <| frame (ModuleLWE.encodeSecret (H 1)) <|
    frame (ModuleLWE.encodeSecret helper) <| frame (ModuleLWE.encodeSecret (inputTop b A Z)) <|
    frame (ModuleLWE.encodeSecret (pubInit 0)) <| frame (ModuleLWE.encodeSecret (pubInit 1)) <|
    frame (ModuleLWE.encodeSecret (pubCompact 0)) (ModuleLWE.encodeSecret (pubCompact 1))
  return {
    publicView := view
    init := fun j => negacyclicMul sq (init 0 j) + init 1 j
    initR := R₀
    compact := fun t => negacyclicMul (autCoeffs p.n (idx t) s) (compact 0 t) + compact 1 t
    compactR := U
    maskIndex := idx
    system := system P
    witness := [] }

/-- Ideal residue distribution of an independent integer Gaussian conditioned
on the public preimage equation. An empty fiber gives a distinct abort tag. -/
def preimage (M : KeySystem p) (law : PMF (Key p)) : PMF (List Bool) := by
  classical
  let fiber : Set (Key p) := {k | ∀ i, ∑ j, negacyclicMul (M.matrix i j) (k j) = M.target i}
  exact if h : ∃ k ∈ fiber, k ∈ law.support then
    (law.filter fiber h).map fun k => true :: ModuleLWE.encodeSecret k
  else PMF.pure [false]

def keys (p : Params) (σ : ℚ) : PMF (Key p) := sampleFun (sampleFun (noise p.q σ))

/-- SampleLeftBlock first samples the right coordinates independently.
In the ideal law, only the diagonal anchor blocks are conditioned on
the remaining target. SamplePre instead conditions the whole vector.
These are distributional definitions. Neither uses an efficient trapdoor
algorithm, hence no claim of efficient simulation is implicit. -/
def left (σ : ℚ) (M : KeySystem p) : PMF (List Bool) := do
  let right ← keys p σ
  preimage M ((keys p σ).map fun v j => if j.val < p.W*p.mB then v j else right j)

def kernels (x : Instance) (b : Bool) : Kernels x.p where
  Z := draw x.p.q x.p.n (x.p.ell * (2*x.p.tau)) x.p.mB x.p.sigmaT
  inputBase := inputBase b
  program A _ s Z inputs := program x b A s Z inputs
  sampleLeftBlock σ M _ _ := left σ M
  samplePre σ M _ _ := preimage M (keys x.p σ)

/-- Indexed by an arbitrary sequence of valid instances. The growth field
is a proposed hardness target only, never asserted by this construction. -/
def indexed (xs : ℕ → Instance) (strength : Growth) : Schedule Bool where
  instanceAt _ n := xs n
  kernels b n := kernels (xs n) b
  strength _ _ := strength

/-- Frozen benchmark for inspecting the concrete games. No asymptotic
hardness claim is appropriate for a fixed parameter set. -/
def schedule (x : Instance) := indexed (fun _ => x) Growth.linearExponent

end
end AdvancedEncryption.ExpLUT.Practical.Compact
