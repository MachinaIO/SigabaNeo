import SigabaNeoStd.Lattices.GPU.Barrett

/-! # Runtime MP12 descriptors

A caller chooses the degree, radix, number of digits per tower and ordered
basis. The two small scratch moduli are used only for signed convolutions.
Byte offsets in this module refer to the beginning of the relevant allocation.
The entries take the packed little-endian records by value. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

/-- Pack the low `k` bits of each field, first field least significant. -/
def pack (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => n%2^k + 2^k*pack k ns

theorem pack_lt (k : ℕ) (ns : List ℕ) : pack k ns < 2^(k*ns.length) := by
  induction ns with
  | nil => simp [pack]
  | cons n ns ih =>
    rw [List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm _ (2^k), pack]
    have h := Nat.mul_le_mul_left (2^k) ih
    rw [Nat.mul_succ] at h
    have := Nat.mod_lt n (show 0 < 2^k by positivity)
    omega

theorem pack_get (k : ℕ) (ns : List ℕ) (i : ℕ) :
    pack k ns / 2^(k*i) % 2^k = ns.getD i 0 % 2^k := by
  induction ns generalizing i with
  | nil => simp [pack, List.getD]
  | cons n ns ih =>
    cases i with
    | zero => simp [pack, List.getD, Nat.add_mod]
    | succ i =>
      rw [pack,Nat.mul_succ,pow_add,Nat.mul_comm _ (2^k), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.zero_add,ih]
      rfl

/-- One NTT modulus with the chosen primitive root of order `2*n`. -/
structure Modulus where
  p : ℕ
  psi : ℕ
  deriving Repr, DecidableEq, Inhabited

namespace Modulus

def inv (t : Modulus) (n : ℕ) := t.p - (t.p-1)/n
def mu (t : Modulus) := Barrett.reciprocal t.p

def packed (t : Modulus) (n : ℕ) : ℕ :=
  pack 64 [t.p, t.psi, t.inv n, t.mu, t.mu / 2^64]

def Valid (t : Modulus) (n : ℕ) :=
  3 ≤ t.p ∧ t.p < 2^64 ∧ t.p.Prime ∧ 2*n ∣ t.p-1 ∧ t.psi < t.p ∧
    t.psi^n % t.p = t.p-1

end Modulus

/-- Secret and sampling options. All fields are runtime values. -/
structure Sampling where
  columns : ℕ := 136
  radius : ℕ := 2
  publicTrials : ℕ := 5
  secretTrials : ℕ := 3
  proposals : ℕ := 128
  refinements : ℕ := 224
  whiteRounds : ℕ := 24
  whiteTies : ℕ := 24
  gadgetTrials : ℕ := 576
  gadgetTies : ℕ := 24
  deriving Repr, DecidableEq

def Sampling.fields (o : Sampling) :=
  [o.columns,o.radius,o.publicTrials,o.secretTrials,o.proposals,o.refinements,
    o.whiteRounds,o.whiteTies,o.gadgetTrials,o.gadgetTies]

structure Sampling.Valid (o : Sampling) : Prop where
  vals : ∀ n ∈ o.fields, n < 2^32
  columns : 0 < o.columns
  radius : o.radius < 2^16
  publicTrials : 0 < o.publicTrials
  secretTrials : 0 < o.secretTrials
  proposals : 0 < o.proposals
  refinements : 0 < o.refinements
  whiteRounds : 0 < o.whiteRounds
  gadgetTrials : 0 < o.gadgetTrials

structure Shape where
  base : ℕ
  n : ℕ
  digits : ℕ
  basis : List Modulus
  mainRoot : ℕ
  auxRoot : ℕ
  sampling : Sampling := {}
  deriving Repr, DecidableEq

namespace Shape

abbrev planes : ℕ := 11
abbrev main : ℕ := 2013265921
abbrev aux : ℕ := 1811939329

variable (s : Shape)

def lower : Modulus := ⟨main, s.mainRoot⟩
def upper : Modulus := ⟨aux, s.auxRoot⟩
def count := s.basis.length
def width := s.count*s.digits
def m := s.sampling.columns
def dim := s.m+s.width
def cells := s.width*s.n
def coords := s.dim*s.n
def largest := s.basis.foldl (fun p t ↦ max p t.p) 0

def logG := Nat.clog 2 (min s.base s.largest) + 3
def g := 2^s.logG
def energy := s.sampling.radius^2*s.m*s.n
def wideGram := decide (s.energy+1 > main/2)
def gramBound := 1 + s.energy*s.width*s.n
def gapCap := min 64 (2*(59-s.logG))
def gap := min s.gapCap (max 36 (2*((s.gramBound.log2+3)/2)))
def scale := s.logG+s.gap/2-22
def sigma := s.g * 2^(s.gap/2)
def components := if s.sigma*8 < aux then 1 else 2
def corrections := if s.sampling.radius*s.cells*64*s.g < main/2 then 1 else 2
def stepWords (half : ℕ) := if half > 2^21 then 2 else 1
def proposalWords := stepWords (s.sigma/2)
def digitHalf := if s.base &&& (s.base-1) = 0 then 4 else 8
def stride := max (planes*s.width) (s.components*s.dim)
def tiles := (s.cells+255)/256

def length (t : Modulus) := Nat.clog s.base t.p
def power (t : Modulus) := s.base^(s.length t-1)
def norm (t : Modulus) := (List.range (s.length t)).foldl (fun x _ ↦ x*s.base*s.base+1) 0

/-- Number of right shifts of the lift half-width. Each step divides the
squared threshold by four. The first comparison can already be strict. -/
def liftHalf (t : Modulus) :=
  let k := t.p^2 / s.norm t
  if k = 0 then s.g else s.g / 2^(k.log2/2+1)

def maxHalf := s.basis.foldl (fun h t ↦ max h (s.liftHalf t)) (s.g/2)
def gadgetWords := (s.sampling.gadgetTrials+8*s.digits)*stepWords s.maxHalf + 3*s.sampling.gadgetTies

def keyWords := s.n*s.m*(s.sampling.publicTrials*s.count+s.sampling.secretTrials*s.width)
def warpWords := s.proposalWords*32*s.sampling.whiteRounds+3*s.sampling.whiteTies
def warps := (s.coords+127)/128
def whiteWords := s.warps*s.warpWords
def perturbWords := s.whiteWords+3
def onlineWords := s.n*s.count*s.gadgetWords
def sampleWords := s.sampling.proposals*s.perturbWords+s.onlineWords

def rootsSize := (2*s.n+2)*8
def roots (i : ℕ) (inverse : Bool) := (2*i+inverse.toNat)*s.rootsSize
def row := 2*(s.count+2)*s.rootsSize
def secret (l : ℕ) := s.row+8*s.coords*s.count+4*l*s.cells*s.m
def gram (l : ℕ) := s.row+8*s.coords*s.count+4*s.cells*(2*s.m+l*s.width)
def bound := s.row+8*(s.coords*s.count+s.cells*s.dim)
def keyStatus := s.bound+8
def keyBytes := s.bound+16

def ap := 8*s.coords
def v := ((8*(s.coords+s.count*s.n)+15)/16)*16
def drawStatus := s.v+16*s.cells
def drawBytes := s.drawStatus+16
def left (l : ℕ) := 4*l*s.stride*s.n
def right (l : ℕ) := s.left (2+l)
def partialSum (j tile : ℕ) := 16*(s.stride*s.n+j*s.tiles+tile)
def comparison := s.partialSum planes 0
def sum := s.comparison+24
def tailBound := s.comparison+68
def workBytes := s.comparison+104
def outStatus := 8*s.coords
def outBytes := s.outStatus+8
def targetBytes := 8*s.count*s.n

/-- The parameter checks on the host, with prime and root validation
expressed mathematically. No restriction on the arithmetic of a tape. -/
structure Valid : Prop where
  degree : ∃ d < 32, s.n = 2^d
  base : 2 ≤ s.base ∧ s.base < 2^32
  digits : 1 ≤ s.digits ∧ s.digits ≤ 64
  towers : 1 ≤ s.count ∧ s.count ≤ 64
  distinct : (s.basis.map Modulus.p).Nodup
  valid : ∀ t ∈ s.basis, t.Valid s.n ∧ s.length t ≤ s.digits
  scratch : s.lower.Valid s.n ∧ s.upper.Valid s.n
  sampling : s.sampling.Valid
  dim : s.dim < 2^32
  keySize : s.keyBytes < 2^64
  workSize : 8*(2*s.stride*s.n+2*planes*s.tiles+13+
    (s.coords+s.count*s.n+1)+2*s.cells+2) < 2^64
  keyTape : 8*s.keyWords < 2^64
  proposalTape : 8*s.perturbWords < 2^64
  gadgetTape : 8*s.onlineWords < 2^64

def fields : List ℕ :=
  [s.base, s.n, s.count, s.digits, s.width, s.dim, s.scale, s.gap,
    s.g, s.g/2^32, s.sigma, s.sigma/2^32,
    s.components, s.corrections, s.proposalWords, s.digitHalf,
    s.gadgetWords, s.gadgetWords/2^32, s.stride, s.stride/2^32, s.tiles, s.tiles/2^32,
    s.keyWords, s.keyWords/2^32, s.whiteWords, s.whiteWords/2^32,
    s.perturbWords, s.perturbWords/2^32, s.onlineWords, s.onlineWords/2^32] ++
    s.sampling.fields

def packed := pack 32 s.fields

def tower (i : ℕ) (t : Modulus) : ℕ :=
  t.packed s.n + 2^320 * pack 64
    [i+2^32*s.length t, s.power t, s.liftHalf t, s.norm t, s.norm t / 2^64]

set_option maxRecDepth 4096
set_option exponentiation.threshold 1536

theorem packed_lt : s.packed < 256^160 := by
  have h := pack_lt 32 s.fields
  rw [show s.fields.length = 40 from rfl, show (2:ℕ)^(32*40) = 256^160 by decide] at h
  exact h

theorem tower_lt (i : ℕ) (t : Modulus) : s.tower i t < 256^80 := by
  have h : t.packed s.n < 2^320 := pack_lt 64 [t.p, t.psi, t.inv s.n, t.mu, t.mu / 2^64]
  have h' : pack 64 [i+2^32*s.length t, s.power t, s.liftHalf t, s.norm t,
      s.norm t / 2^64] < 2^320 :=
    pack_lt 64 [i+2^32*s.length t, s.power t, s.liftHalf t, s.norm t, s.norm t / 2^64]
  unfold tower
  omega

theorem perturb_pos : 0 < s.perturbWords := by unfold perturbWords; omega

variable {s}

theorem Valid.n_pos (h : s.Valid) : 0 < s.n := by
  obtain ⟨d,_,hd⟩ := h.degree
  rw [hd]
  positivity

theorem Valid.width_pos (h : s.Valid) : 0 < s.width :=
  Nat.mul_pos h.towers.1 h.digits.1

theorem Valid.key_pos (h : s.Valid) : 0 < s.keyWords :=
  Nat.mul_pos (Nat.mul_pos h.n_pos h.sampling.columns) <|
    Nat.add_pos_left (Nat.mul_pos h.sampling.publicTrials h.towers.1) _

theorem Valid.sample_pos (h : s.Valid) : 0 < s.sampleWords :=
  Nat.add_pos_left (Nat.mul_pos h.sampling.proposals s.perturb_pos) _

theorem Valid.gap_le (h : s.Valid) : s.gap ≤ 64 ∧ s.scale ≤ 37 := by
  have log : s.logG ≤ 35 := by
    have le : min s.base s.largest ≤ 2^32 := (min_le_left _ _).trans h.base.2.le
    exact Nat.add_le_add_right (Nat.clog_le_of_le_pow le) 3
  unfold scale gap gapCap
  omega

end Shape
end SigabaNeo.Lattices.GPU.Trapdoor
