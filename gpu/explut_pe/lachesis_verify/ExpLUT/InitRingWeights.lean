import ExpLUT.InitRingPowers
import ExpLUT.InitRingChain

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fixtures

/-- The integer multiplier used before dropping auxiliary towers.
The low product is q. All towers, including the auxiliary ones, encode
the same centered representative of the CRT projector. -/
def centeredWeight (l d : Nat) :=
  let q := Compact16.smallMod fixture l
  let w := Compact16.weight fixture l d
  (w : Int) - (q : Int)*nearest q w

def basis (b : Bool) : Basis where
  table := fixture
  weight d t := (centeredWeight (setupMode b).L d % (fixture.q t : Int)).toNat

/-- Host-side recurrence of Ring::init and center<true>. Low towers
are initialized sparsely. Higher towers begin at zero. -/
def start (d t : Nat) :=
  if d/3 = t then 1024^(d%3) % fixture.q t else 0

def peel (d : Nat) : Nat → Nat → Nat
  | 0,t => start d t
  | k+1,t => if k < t then Projection.lower (peel d k t) (peel d k k) (fixture.q k)
      (fixture.q t) (fixture.cross k t) else peel d k t

def hostWeight (l d t : Nat) :=
  if t < l then start d t else
    let q := fixture.q t
    peel d l t * (q - Compact16.smallMod fixture l % q) % q

set_option maxHeartbeats 8000000 in
theorem host_match : ∀ b : Bool, ∀ d : Fin (3*(setupMode b).L), ∀ t : Fin (2*(setupMode b).L),
    hostWeight (setupMode b).L d t = (basis b).weight d t := by
  decide +kernel

theorem exact_dc {b : Bool} {w : Words} (enc : Encoded (setupMode b).L w fixture)
    (x : Poly Nat) (d j : Nat) (z : Int)
    (rep : Fourier.Represents fixture (setupMode b).L x j z)
    (t : Nat) (ht : t < (setupMode b).L) :
    let y := layer (2*(setupMode b).L) fun v i =>
      x v i * (basis b).weight d v % fixture.q v
    let f := fixture.modular.down (setupMode b).L y t j
    f < fixture.q t ∧ (f : Int) =
      nearest (fixture.aux (setupMode b).L) (z * centeredWeight (setupMode b).L d) % fixture.q t := by
  refine Fourier.project (valid b) enc ?_ t ht
  intro u hu
  have pos := (enc.size u hu).1
  have nonneg := Int.emod_nonneg (centeredWeight (setupMode b).L d)
    (show (fixture.q u : Int) ≠ 0 by omega)
  simp only [layer,memo_eq,basis,Int.natCast_emod,Int.natCast_mul,rep u hu,
    Int.toNat_of_nonneg nonneg]
  exact (Int.mul_emod _ _ _).symm

end Fixtures
end ExpLUT.InitPTX.Ring
