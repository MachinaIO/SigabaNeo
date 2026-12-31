import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Reusing one key for adaptively chosen targets

A policy sees the public row and the complete list of earlier targets
and replies, including failures. The newest exchange comes first. Each
reply uses fresh independent bytes. Only key generation is charged once.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile Hardware
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

namespace Adaptive

variable {b w : ℕ}

abbrev Reply (w : ℕ) := Option (Generated.Coordinates w)
abbrev History (w : ℕ) := List (Target × Reply w)
abbrev Policy (w : ℕ) := Public w → History w → PMF Target
abbrev View (w : ℕ) := Option (Public w × History w)

/-- A query can depend on all previous responses and its own random coins. -/
def run (ask : History w → PMF Target) (answer : Target → PMF (Reply w)) :
    ℕ → History w → PMF (History w)
  | 0, history => PMF.pure history
  | k+1, history => (ask history).bind fun u ↦
      (answer u).bind fun x ↦ run ask answer k ((u,x) :: history)

theorem run_close (ask : History w → PMF Target) {f g : Target → PMF (Reply w)} {δ : ℝ≥0∞}
    (h : ∀ u, CloseTo (f u) (g u) δ) (k : ℕ) (history : History w) :
    CloseTo (run ask f k history) (run ask g k history) (k * δ) := by
  induction k generalizing history with
  | zero => exact (CloseTo.refl _).mono zero_le
  | succ k ih =>
    rw [run, run, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply CloseTo.bind_right
    intro u _
    exact ((h u).bind_left (fun x ↦ run ask f k ((u,x) :: history))).trans
      (CloseTo.bind_right _ (fun x _ ↦ ih ((u,x) :: history)))

def answer {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target) : PMF (Reply w) :=
  ((uniformCoinBytes (8 * Layout.sampleWords b w)).map (Layout.output h u)).map Layout.Output.read

theorem hides {a : Public w} {t t' : Secret w} (h : Generated b a t) (h' : Generated b a t')
    (ask : Policy w) (k : ℕ) :
    CloseTo (run (ask a) (answer h) k []) (run (ask a) (answer h') k [])
      (k * ENNReal.ofReal (1/2^148)) := by
  apply run_close
  intro u
  exact (Layout.output_hides h u h').map Layout.Output.read

variable (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (ask : Policy w) (k : ℕ)

def session (r : ByteArray) : PMF (View w) :=
  match e : Layout.trapGen b w r with
  | none => PMF.pure none
  | some (a,_t) =>
    let valid := (Layout.trapGen_correct hb hc hw e).1
    (run (ask a) (answer valid) k []).map fun xs ↦ some (a,xs)

def reference (b : ℕ) (ask : Policy w) (k : ℕ) : Option (Public w) → PMF (View w)
  | none => PMF.pure none
  | some a => (run (ask a) (publicReply b a) k []).map fun xs ↦ some (a,xs)

def real := (uniformCoinBytes (8 * Layout.keyWords w)).bind (session hb hc hw ask k)

def ideal (b : ℕ) (ask : Policy w) (k : ℕ) : PMF (View w) :=
  ((PMF.uniformOfFintype (Public w)).map some).bind (reference b ask k)

theorem close :
    CloseTo (real hb hc hw ask k) (ideal b ask k)
      (k * ENNReal.ofReal (1/2^149) + (2^131:ℝ≥0∞)⁻¹) := by
  have hp := (Layout.public_uniform b hw).bind_left (reference b ask k)
  rw [PMF.bind_map, PMF.bind_map] at hp
  refine CloseTo.trans (CloseTo.bind_right _ ?_) hp
  intro r _
  simp only [Function.comp_apply]
  unfold session
  split
  · rename_i e
    rw [e]
    exact (CloseTo.refl _).mono zero_le
  · rename_i a t e
    have valid := (Layout.trapGen_correct hb hc hw e).1
    have ha (u : Target) : CloseTo (answer valid u) (publicReply b a u)
        (ENNReal.ofReal (1/2^149)) := by
      rw [answer, Layout.output_distribution]
      exact reply_close valid u
    have he : reference b ask k ((Layout.trapGen b w r).map Prod.fst) =
        (run (ask a) (publicReply b a) k []).map (fun xs ↦ some (a,xs)) := by
      rw [e]
      rfl
    exact he.symm ▸ (run_close (ask a) ha k []).map (fun xs ↦ some (a,xs))

/-- The bound is for the joint observation, with a single initial key. -/
theorem close_many (hk : k ≤ 2^20) :
    CloseTo (real hb hc hw ask k) (ideal b ask k) (ENNReal.ofReal (1/2^128)) := by
  have hm : (k : ℝ≥0∞) ≤ 2^20 := by exact_mod_cast hk
  refine (close hb hc hw ask k).mono
    ((add_le_add (mul_le_mul_of_nonneg_right hm zero_le) le_rfl).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]

end Adaptive

end
end SigabaNeo.Lattices.GPU.Trapdoor
