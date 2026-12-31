import SigabaNeoStd.GPU.PTX.Block.Symbolic

/-!
# Constant-division sequence in the two-prime kernels

The high product, difference and two shifts are the instructions emitted
by nvcc for unsigned remainder modulo either prime. The argument may be
any unsigned 64-bit word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def remainder (m p : UInt64) (x : UInt64) : UInt64 :=
  let h := hi64 x m
  let d := shrw 64 (shrw 64 (x-h) 1 + h) 30
  x - d*p

def modQ := remainder 1229782928473866755 2013265921
def modAux := remainder 3416063705287649453 1811939329

private theorem shr_exact (x : UInt64) (n : UInt64) (hn : n.toNat ≤ 64) :
    (shrw 64 x n).toNat = x.toNat / 2^n.toNat := by
  rw [shrw_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt x.toNat_lt,
    Nat.mod_eq_of_lt (by omega : n.toNat < 2^32), show Nat.min n.toNat 64 = n.toNat from min_eq_left hn]

private theorem correct (m p : ℕ) (hm : m < 2^64) (hp : p < 2^64)
    (quotient : ∀ y < 2^64, let h := y*m/2^64
      ((y-h)/2+h)/2^30 = y/p) (x : UInt64) :
    (remainder (UInt64.ofNat m) (UInt64.ofNat p) x).toNat = x.toNat % p := by
  have hx := x.toNat_lt
  let h := hi64 x (UInt64.ofNat m)
  have hl' : x.toNat * m / 2^64 ≤ x.toNat := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
    exact le_trans (Nat.mul_le_mul_left _ hm.le) (by omega)
  have he : h.toNat = x.toNat * m / 2^64 := by
    unfold h hi64
    rw [toNat_ofNat_lt hm,toNat_ofNat_lt (by omega)]
  have hl : h.toNat ≤ x.toNat := he.le.trans hl'
  have hs : (x-h).toNat = x.toNat - h.toNat := by
    rw [UInt64.toNat_sub]; omega
  have hd : (shrw 64 (shrw 64 (x-h) 1 + h) 30).toNat = x.toNat / p := by
    rw [shr_exact _ _ (by decide), UInt64.toNat_add, shr_exact _ _ (by decide), hs]
    change ((x.toNat - h.toNat) / 2 + h.toNat) % 2^64 / 2^30 = _
    rw [Nat.mod_eq_of_lt (by omega), he]
    exact quotient _ hx
  have lim := Nat.div_mul_le_self x.toNat p
  unfold remainder
  rw [UInt64.toNat_sub,UInt64.toNat_mul,hd,toNat_ofNat_lt hp,Nat.mod_def x.toNat p,
    Nat.mul_comm p]
  omega

theorem modQ_eq (x : UInt64) : (modQ x).toNat = x.toNat % 2013265921 := by
  exact correct 1229782928473866755 2013265921 (by decide) (by decide)
    (fun _ _ => by dsimp only; omega) x

theorem modAux_eq (x : UInt64) : (modAux x).toNat = x.toNat % 1811939329 := by
  exact correct 3416063705287649453 1811939329 (by decide) (by decide)
    (fun _ _ => by dsimp only; omega) x

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
