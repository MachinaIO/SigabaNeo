import PE.ExpLUT.Practical.FiniteSampler
import PE.ExpLUT.Practical.CompactCorrectness
import PE.ExpLUT.Practical.Proofs

/-! The compact family in coefficient coordinates. The public evaluation
and online evaluation share a traversal of the radix tree. Keeping the public
projection permits recomputing the cache instead of serializing it in the key. -/
namespace AdvancedEncryption.ExpLUT.Practical.FinitePE

open SigabaNeo.Lattices SigabaNeo.Foundations Cslib Compact PreimageSampling
noncomputable section
set_option maxHeartbeats 1200000

/-- Coefficient storage in whole 64-bit words. No claim about LDL pivots. -/
structure Fits (p : Params) : Prop where
  alg : p.AlgOK
  hn : 0 < p.n
  hq : 0 < p.q
  hQ : 0 < p.Q
  qBits : p.q ≤ 2^(64*p.qPrimes.length)
  QBits : p.Q ≤ 2^(128*p.qPrimes.length)
  towers : p.qPrimes.length ≤ 32
  limb : p.crtBits ≤ 31
  dimension : p.n ≤ 32768
  indices : (p.mB + companions p) * p.n * (2*p.qPrimes.length) < 2^64

set_option maxRecDepth 6000 in
theorem small_fits : Fits small := by
  refine ⟨small_algOK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxRecDepth 6000 in
theorem noisy_fits : Fits smallNoisy := by
  refine ⟨smallNoisy_algOK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxRecDepth 6000 in
theorem calendar_fits : Fits calendar := by
  refine ⟨calendar_algOK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def m (p : Params) := 2*p.tau
def helpers (p : Params) := p.helperIndices.length * m p
abbrev PK (p : Params) := Anchor p × (Fin 2 → R p) × (Fin 2 → Fin (m p) → R p) ×
  (Fin 2 → Fin (helpers p) → R p) × Inputs p × (Fin 2 → Fin (companions p) → Big p)
abbrev CT (p : Params) := (Fin p.mB → Big p) × R p × (Fin (m p) → R p) ×
  (Fin (helpers p) → R p) × Inputs p × (Fin (companions p) → Big p)
abbrev Attr (p : Params) := Fin p.ell → Fin p.alphabet

structure BP (p : Params) where
  depth : ℕ
  positive : 0 < depth
  bound : depth ≤ p.tMax
  read : Fin depth → Fin p.ell
  table : Fin depth → Fin p.W → Fin p.w

variable {p : Params}

def BP.lookup (F : BP p) (i : Fin F.depth) (u : ℕ) : ℕ :=
  if h : u < p.W then (F.table i ⟨u,h⟩).val else 0

def BP.result (F : BP p) (x : Attr p) : ℕ :=
  (List.finRange F.depth).foldl (fun z i =>
    F.lookup i (z + p.w * (x (F.read i)).val)) 0

def base (p : Params) (k j : ℕ) := p.helperIndices.idxOf k * m p + j

def toPublic (K : PK p) : Compact.Public p :=
  let H := fun k r j => atD (K.2.2.2.1 (if r = (0 : ℕ) then 0 else 1)) (base p k j)
  { anchor := K.1
    messageRow := K.2.1
    init := fun r j => atD (K.2.2.1 (if r = 0 then 0 else 1)) j
    H := H
    top := fun a j => if a < p.ell then atD K.2.2.2.2.1 (a*m p+j)
      else autCoeffs p.n (mask p a) (H (group p (p.W-switchExponent p a)) 0 j)
    compressed := fun r j => atD (K.2.2.2.2.2 (if r = 0 then 0 else 1)) j }

def bottom (K : PK p) (C : CT p) (a j : ℕ) : R p :=
  if a < p.ell then atD C.2.2.2.2.1 (a*m p+j) else
    let k := group p (p.W-switchExponent p a)
    autCoeffs p.n (mask p a) ((toPublic K).H k 1 j - atD C.2.2.2.1 (base p k j))

/-- The six input blocks of E carry independent errors in ciphertext order. -/
def encrypt (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) : CT p :=
  let P := toPublic K
  let sq := secret p s
  let payload := fun k j => negacyclicMul (autCoeffs p.n k sq) (gad p 0 j) + gad p 1 j
  let h := fun i : Fin (helpers p) =>
    let k := p.helperIndices[i.val/m p]?.getD 1
    let j := i.val % m p
    negacyclicMul sq (P.H k 0 j) + P.H k 1 j + E.2.2.2.1 i - payload k j
  let bot := fun i : Fin (p.ell*(2*p.tau)) =>
    let a := i.val / m p
    let j := i.val % m p
    let value := if ha : a < p.ell then (x ⟨a,ha⟩).val else 0
    negacyclicMul (mono (p.w*value) 1) (payload 1 j) -
      negacyclicMul sq (P.top a j) + E.2.2.2.2.1 i
  let partialCT : CT p := (E.1,E.2.1,E.2.2.1,h,bot,E.2.2.2.2.2)
  (fun i => negacyclicMul s (K.1 0 i) + K.1 1 i + E.1 i,
   negacyclicMul sq (P.messageRow 0) + P.messageRow 1 + E.2.1 + mono 0 (Compact.payload p.q b),
   fun j => negacyclicMul sq (P.init 0 j) + P.init 1 j + E.2.2.1 j - payload 1 j,
   h, bot, fun t =>
    let a := t.val/2/p.tau/m p
    let u := autCoeffs p.n (mask p a) s
    let y := bottom K partialCT a (t.val/2/p.tau%m p)
    let z : Big p := fun i => (p.p : ZMod p.Q) * (digit p (t.val/2%p.tau) y i : ZMod p.Q)
    negacyclicMul u (P.compressed 0 t) + P.compressed 1 t + E.2.2.2.2.2 t -
      (if t.val % 2 = 0 then negacyclicMul u z else z))

abbrev Pair (p : Params) := Mat p × (ℕ → R p)

/-- The first row is public. Only the lower row uses ciphertext companions. -/
def multiply (K : PK p) (C : CT p) (a : ℕ) (A : Pair p) : Pair p :=
  (mulPK (toPublic K) a A.1, fun j =>
    (∑ d : Fin p.tau,
      (negacyclicMul (A.2 d) (Compact.dec p d ((toPublic K).top a j)) +
      negacyclicMul (A.2 (p.tau+d.val)) (Compact.dec p d (bottom K C a j)))) +
    ∑ d : Fin p.tau, product p (fun _ k =>
      dc p (atD C.2.2.2.2.2 (offset p a j d (k/p.tau))) (k%p.tau)) A.1 0 (p.tau+d.val))

def route (K : PK p) (C : CT p) (A : Pair p) (e : ℕ) : Pair p :=
  (List.range p.r).foldl (fun B t =>
    let d := e / p.B^t % p.B
    if d = 0 then B else
      let k := group p (d * p.B^t)
      let a := p.ell + t*(p.B-1) + (d-1)
      let T := multiply K C a (fun r j => autCoeffs p.n k (B.1 r j),
        fun j => autCoeffs p.n k (B.2 j))
      (product p ((toPublic K).H k) T.1,
        fun j => T.2 j + product p (fun _ l => atD C.2.2.2.1 (base p k l)) T.1 0 j)) A

def lut (F : BP p) (i : Fin F.depth) (e : ℕ) : Mat p :=
  let v : R p := ∑ u : Fin p.W,
    let z := F.lookup i u
    let t := group p e * (2*p.n-u.val)
    if i.val+1 = F.depth then mono t ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹)
    else mono (t+z) (p.W : ZMod p.q)⁻¹
  fun r j => negacyclicMul v (gad p r j)

def evaluate (K : PK p) (C : CT p) (F : BP p) : Pair p :=
  (List.finRange F.depth).foldl (fun A i =>
    let B := multiply K C (F.read i) A
    let Y := fun e : Fin p.W => route K C B e
    (fun r j => ∑ e, product p (Y e).1 (lut F i e) r j,
     fun j => ∑ e, product p (fun _ => (Y e).2) (lut F i e) 0 j))
    ((toPublic K).init, atD C.2.2.1)

/-- Replace the fixed one-query output block in Compact.system by the
public projection of the arbitrary BP. Other blocks retain their layout. -/
def matrix (K : PK p) (F : BP p) : KeySystem p :=
  let S := system (toPublic K)
  let start := p.keyLength - m p
  { S with matrix := fun i j =>
      if j.val < start then S.matrix i j else
      if i.val = 0 then (evaluate K 0 F).1 0 (j.val-start) else 0 }

def target (K : PK p) (T : Trap p) (F : BP p) (v : Key p) (i : Fin p.W) : Input p :=
  let M := matrix K F
  let u := M.target i - ∑ j : Fin p.keyLength,
    if j.val < p.W*p.mB then 0 else negacyclicMul (M.matrix i j) (v j)
  ⟨fun j => down p (atD (K.1 0) j), T, autCoeffs p.n (group p (p.W-i.val)) u⟩

def assemble (v : Key p) (anchors : Fin p.W → Column p) : Key p := fun j =>
  if h : j.val / p.mB < p.W then
    let a := anchors ⟨_, h⟩
    autCoeffs p.n (group p (j.val/p.mB)) (atD (Fin.addCases a.1 a.2) (j.val%p.mB))
  else v j

def extended (K : PK p) (F : BP p) (C : CT p) (c : Fin p.keyLength) : R p :=
  let h := p.helperIndices.length
  let j := c.val - p.W*p.mB
  let d := j - p.W*h*m p
  let u := d - p.W*p.mc*p.tau
  if c.val < p.W*p.mB then
    autCoeffs p.n (group p (c.val/p.mB))
      (down p (atD C.1 (c.val%p.mB)) - down p (atD (K.1 1) (c.val%p.mB)))
  else if j < p.W*h*m p then
    autCoeffs p.n (group p (j/(h*m p))) (atD C.2.2.2.1 (j%(h*m p)) -
      atD (K.2.2.2.1 1) (j%(h*m p))) + gad p 1 (j%m p)
  else if d < p.W*p.mc*p.tau then
    let i := d/p.tau%p.mc
    autCoeffs p.n (group p (d/(p.mc*p.tau)))
      (dc p (atD C.1 i) (d%p.tau) - dc p (atD (K.1 1) i) (d%p.tau))
  else if u < p.W then 0
  else (evaluate K C F).2 (u-p.W) - (evaluate K 0 F).1 1 (u-p.W)

def phase (K : PK p) (F : BP p) (k : Key p) (C : CT p) : RingOf p :=
  Negacyclic.ofCoeffs C.2.1 - Negacyclic.ofCoeffs (K.2.1 1) -
    ∑ j, Negacyclic.ofCoeffs (extended K F C j) * Negacyclic.ofCoeffs (k j)

def decrypt (H : Fits p) (K : PK p) (F : BP p) (k : Key p) (C : CT p) :=
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  decodeBit H.hn (phase K F k C)

/-- The evidence fields are witnesses for the row identities and error
budget. No secret or error witness is an argument of decrypt. -/
structure Evidence (p : Params) where
  s : Fin p.W → RingOf p
  em : RingOf p
  error : Fin p.keyLength → RingOf p
  maskRow : Fin p.keyLength → RingOf p

def audit (K : PK p) (F : BP p) (k : Key p) (C : CT p) (e : Evidence p) :
    Compact.Transcript p where
  M := matrix K F
  k := k
  s := e.s
  y j := Negacyclic.ofCoeffs (extended K F C j)
  κ := 0
  cm := Negacyclic.ofCoeffs C.2.1
  d₂ := Negacyclic.ofCoeffs (K.2.1 1)
  em := e.em
  error := e.error
  mask := e.maskRow

theorem authorized (H : Fits p) (K : PK p) (F : BP p) (x : Attr p) (b : Bool)
    (k : Key p) (C : CT p) (e : Evidence p) (auth : F.result x = 0)
    (rows : (audit K F k C e).Encoded (F.result x) b)
    (budget : let _ : NeZero p.q := ⟨H.hq.ne'⟩
              cnorm (audit K F k C e).residual < (p.q+2)/4) :
    decrypt H K F k C = b := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  have eq : phase K F k C = (audit K F k C e).phase := by
    simp only [phase, Compact.Transcript.phase, audit, Pi.zero_apply, sub_zero]
  rw [decrypt, eq]
  exact Compact.Transcript.decrypt_correct _ H.hn rows auth budget

#print axioms small_fits
#print axioms noisy_fits
#print axioms calendar_fits
#print axioms authorized

end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
