import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainderSteps

/-!
# Instructions 1251 to 1273 of raw_matrix_mul_kernel

The wide division leaves the remainder of the doubled accumulator modulo the doubled
prime in register 711, above three zero words, with the shift count 97 in register 703.
The compiled 128-bit right shift by that count is a chain of 32-bit funnel shifts and
selections. It halves the remainder into register 60 and jumps to instruction 1274.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {p x : ℕ}

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-- The return of the wide path: the doubled remainder is shifted back into the residue
modulo `p`. Registers below 60 are kept. -/
theorem leave (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (p0 : 0 < p) (hp : p < 2^31) (keep : ∀ r ∈ ρ, r.1 < 60)
    (h : Abs s 1251 ([(703,97),(903,0),(709,0),(710,0),(711,u ((2*x)%(2*p)))] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 1274 ((60,u (x%p))::ρ) := by
  have hr : x % p < 2^31 := lt_trans (Nat.mod_lt _ p0) hp
  have hr' : x % p < 2^32 := hr.trans (by decide)
  rw [Nat.mul_mod_mul_left] at h
  obtain ⟨a,la,ha⟩ := shfStep (R := R) (M := M) (N := N) (x := 0) (y := 0) (n := 97)
    h hc hw rfl rfl
  rw [funnel_zero] at ha
  obtain ⟨b,lb,hb⟩ := steps (R := R) (M := M) (N := N) ha hc hw 3
    [(941,0),(940,0),(939,32),(938,0),
      (703,97),(903,0),(709,0),(710,0),(711,u (2*(x%p)))] rfl rfl
  obtain ⟨c,lc,hc'⟩ := shfStep (R := R) (M := M) (N := N) (x := 0) (y := 0) (n := 97)
    hb hc hw rfl rfl
  rw [funnel_zero] at hc'
  obtain ⟨d,ld,hd⟩ := steps (R := R) (M := M) (N := N) hc' hc hw 1
    [(943,0),(942,0),(941,0),(940,0),(939,32),(938,0),
      (703,97),(903,0),(709,0),(710,0),(711,u (2*(x%p)))] rfl rfl
  obtain ⟨e,le,he⟩ := shfStep (R := R) (M := M) (N := N)
    (x := 0) (y := u (2*(x%p))) (n := 97) hd hc hw rfl rfl
  obtain ⟨f,lf,hf⟩ := steps (R := R) (M := M) (N := N) he hc hw 1
    [(945,funnel 0 (u (2*(x%p))) 97),(944,funnel 0 (u (2*(x%p))) 97),
      (943,0),(942,0),(941,0),(940,0),(939,32),(938,0),
      (703,97),(903,0),(709,0),(710,0),(711,u (2*(x%p)))] rfl rfl
  obtain ⟨g,lg,hg⟩ := shfStep (R := R) (M := M) (N := N)
    (x := u (2*(x%p))) (y := 0) (n := 97) hf hc hw rfl rfl
  rw [funnel_half hr] at hg
  obtain ⟨i,li,hi⟩ := steps (R := R) (M := M) (N := N) hg hc hw 12
    [(60,insert64 0 (low32 (u (x%p))) 32 32),(957,low32 (u (x%p))),(956,0),
      (955,u (x%p)),(954,0),(953,0),(952,0),(951,u (x%p)),(950,0),(949,64),(948,0),
      (947,u (x%p)),(946,u (x%p)),
      (945,funnel 0 (u (2*(x%p))) 97),(944,funnel 0 (u (2*(x%p))) 97),
      (943,0),(942,0),(941,0),(940,0),(939,32),(938,0),
      (703,97),(903,0),(709,0),(710,0),(711,u (2*(x%p)))] rfl rfl
  rw [low32_ofNat hr', field hr'] at hi
  obtain ⟨z,lz,hz⟩ := branch (R := R) (M := M) (N := N) hi hc (dest := 1274) (g := none)
    rfl rfl
  refine ⟨z,la.before (lb.before (lc.before (ld.before (le.before (lf.before
    (lg.before (li.before lz))))))),?_⟩
  exact hz.sub (reframe (B := [(60,u (x%p))]) (by live) rfl keep)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
