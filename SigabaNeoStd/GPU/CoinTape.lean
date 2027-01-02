import SigabaNeo.Trusted.Fixed.Submission
import SigabaNeoStd.GPU.ABI

/-! # The fixed circuit random tape and the ABI v1 coin buffer

The bridge is a bijection on the whole tape, including unused high bits.
A kernel may fail and may return several correlated fields.
-/
namespace SigabaNeo.Hardware

open Fixed
open scoped ENNReal

def digitsLE {n : ℕ} (r : Tape (8 * n)) (i : Fin n) : Fin 256 :=
  ⟨r.val / 2 ^ (8 * i.val) % 256, Nat.mod_lt _ (by decide)⟩

theorem digitsLE_injective (n : ℕ) : Function.Injective (digitsLE (n := n)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8 * n
  · let i : Fin n := ⟨j / 8, by omega⟩
    have he : x.val / 2 ^ (8 * i.val) % 2 ^ 8 = y.val / 2 ^ (8 * i.val) % 2 ^ 8 :=
      congrArg Fin.val (congrFun h i)
    have hb := congrArg (fun a : ℕ => a.testBit (j % 8)) he
    have hj' : j % 8 < 8 := Nat.mod_lt _ (by decide)
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hj', Bool.true_and,
      Nat.testBit_div_two_pow, show j % 8 + 8 * i.val = j from Nat.mod_add_div j 8] using hb
  · have h' (z : Tape (8 * n)) : z.val.testBit j = false := by
      conv => lhs; rw [← Nat.mod_eq_of_lt z.isLt]
      simp [Nat.testBit_mod_two_pow, hj]
    rw [h', h']

noncomputable def digitsEquiv (n : ℕ) : Tape (8 * n) ≃ (Fin n → Fin 256) :=
  Equiv.ofBijective digitsLE <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨digitsLE_injective n, by
      rw [Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin, pow_mul]
      rfl⟩

def tapeBytes {n : ℕ} (r : Tape (8 * n)) : ByteArray := bytesOfFn (digitsLE r)

@[simp] theorem tapeBytes_size {n : ℕ} (r : Tape (8 * n)) : (tapeBytes r).size = n :=
  bytesOfFn_size _

@[simp] theorem tapeBytes_get {n : ℕ} (r : Tape (8 * n)) (j : ℕ) (hj : j < n) :
    ((tapeBytes r).data.getD j 0).toNat = r.val / 2 ^ (8 * j) % 256 := by
  simp [tapeBytes, bytesOfFn, Array.getD, hj, digitsLE]

theorem tapeBytes_law (n : ℕ) :
    Fixed.law (8 * n) tapeBytes = uniformCoinBytes n := by
  have hu : Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin 256) = uniformByteFn n := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi_const,
      Fintype.card_fin, Nat.cast_pow]
    norm_num [uniformByteFn]
  unfold uniformCoinBytes
  rw [← hu, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (digitsEquiv n), PMF.map_comp]
  rfl

/-- Transport an arbitrary *joint* observation through the exact byte packing. -/
theorem tapeBytes_map {α : Type} (n : ℕ) (f : ByteArray → α) :
    (uniformCoinBytes n).map f = Fixed.law (8 * n) (fun r => f (tapeBytes r)) := by
  rw [← tapeBytes_law, Fixed.law, PMF.map_comp]
  rfl

theorem empty_of_size {b : ByteArray} (h : b.size = 0) : b = ByteArray.empty := by
  apply ByteArray.ext
  exact Array.ext h fun i hi _ => by change i < b.size at hi; omega

variable {Γ Δ : List Ty}

/-- One tape convention for native launches, ABI calls and finite controllers. -/
structure Agreement (s : Subcircuit Γ Δ) (bytes : ℕ)
    (run : Env Γ → ByteArray → Env Δ) : Prop where
  coins : s.circuit.coins = 8 * bytes
  refines : s.Refines (fun x r => run x (tapeBytes (r.cast coins).toFin))

namespace Agreement

variable {s : Subcircuit Γ Δ} {bytes : ℕ} {run : Env Γ → ByteArray → Env Δ}

private theorem onTape_law {n : ℕ} (h : n = 8 * bytes) (x : Env Γ) :
    Fixed.law n (fun r => run x (tapeBytes ((BitVec.ofFin r).cast h).toFin)) =
      (uniformCoinBytes bytes).map (run x) := by
  subst n
  rw [tapeBytes_map]
  rfl

/-- The joint law includes every status bit and correlation between output ports. -/
theorem distribution (h : Agreement s bytes run) (x : Env Γ) :
    (uniformCoinBytes bytes).map (run x) = s.circuit.law x := by
  rw [← onTape_law h.coins]
  exact congrArg (Fixed.law s.circuit.coins) (funext fun r => h.refines x (BitVec.ofFin r))

theorem pageLaw (h : Agreement s bytes run) (x : Env Γ) :
    (uniformCoinBytes bytes).map (fun b => result (run x b)) =
      Fixed.law s.circuit.coins (fun r =>
        s.page.body.eval (bindings x s.page.args s.circuit.coins r)) := by
  rw [s.page.distribution, ← h.distribution, PMF.map_comp]
  rfl

/-- A deterministic call does not require a random input, even an unused one. -/
theorem noTape (h : Agreement s bytes run) (det : bytes = 0) (x : Env Γ) :
    run x ByteArray.empty = s.circuit.run x 0 := by
  refine Eq.trans ?_ (h.refines x 0)
  exact congrArg (run x) (empty_of_size ((tapeBytes_size _).trans det)).symm

end Agreement

end SigabaNeo.Hardware
