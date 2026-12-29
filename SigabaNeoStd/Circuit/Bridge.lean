import SigabaNeoStd.Circuit.Words
import SigabaNeo.Trusted.Fixed.Machine

/-!
# Two exact translations at a fixed finite interface

These are existence proofs by finite tables, with no uniformity or efficiency claim.
The reverse construction only emits standard gates. The forward construction uses
cslib-frontier's finite-control lookup machine. Both preserve each coin string.
-/
namespace SigabaNeo.Fixed

variable {Γ Δ : List Ty} {t u : Ty}

private theorem finiteVal (t : Ty) : Finite (Val t) := by
  refine Finite.of_injective (fun v : Val t ↦ v.data.toFin) ?_
  intro x y h
  exact congrArg Val.mk (congrArg BitVec.ofFin h)

private theorem finiteEnv (Γ : List Ty) : Finite (Env Γ) := by
  induction Γ with
  | nil =>
    apply Finite.of_surjective (fun _ : Unit ↦ (Bundle.nil : Env []))
    intro ρ
    cases ρ
    exact ⟨(), rfl⟩
  | cons t Γ ih =>
    let _ := finiteVal t
    let _ := ih
    apply Finite.of_surjective (fun x : Val t × Env Γ ↦ Bundle.cons x.1 x.2)
    intro ρ
    cases ρ with
    | cons x xs => exact ⟨(x, xs), rfl⟩

theorem Circuit.toMachine (g : Circuit Γ Δ) :
    ∃ m : Machine Γ Δ, m.law = g.law ∧
      ∃ h : m.coins = g.coins, ∀ x r, m.output x r = g.run x ((BitVec.ofFin r).cast h) := by
  let _ := finiteEnv Γ
  obtain ⟨c, k, S, hS, tm, hc⟩ := Turing.MultiTapeTM.computableInTimeAndSpace_of_finite
    (encIn := inputCode Γ g.coins) (encOut := outputCode Δ) (Function.uncurry g.output)
  exact ⟨⟨g.coins, g.output, k, S, hS, tm, c, 0, hc⟩, rfl, rfl, fun _ _ ↦ rfl⟩

namespace Synthesis

/-- A deterministic single-output circuit. -/
def Realizes (f : Env Γ → Val t) : Prop :=
  ∃ g : Circuit Γ [t], g.coins = 0 ∧ ∀ x r, g.run x r = .cons (f x) .nil

theorem constant (v : Val t) : Realizes (fun _ : Env Γ ↦ v) :=
  ⟨.bind (.const v) (.ret (.cons (.wire .here) .nil)), rfl, fun _ _ ↦ rfl⟩

def test (i : Ref Γ u) (v : Val u) : Circuit Γ [.bit] :=
  .bind (.const v) (.bind (.equal (.wire (.prev i)) (.wire .here))
    (.ret (.cons (.wire .here) .nil)))

def mux (t : Ty) : Circuit [.bit, t, t] [t] :=
  .bind (.select (.wire .here) (.wire (.prev .here)) (.wire (.prev (.prev .here))))
    (.ret (.cons (.wire .here) .nil))

theorem choose (i : Ref Γ u) (v : Val u) {a b : Env Γ → Val t}
    (ha : Realizes a) (hb : Realizes b) :
    Realizes (fun x ↦ if x.get i = v then a x else b x) := by
  obtain ⟨ga, ca, ha⟩ := ha
  obtain ⟨gb, cb, hb⟩ := hb
  refine ⟨.seq (.parallel (test i v) (.parallel ga gb)) (mux t), ?_, ?_⟩
  · change 0 + ((gb.coins + ga.coins) + 0) = 0
    rw [ca, cb]
  intro x r
  rw [Circuit.run.eq_3, Circuit.run.eq_4, Circuit.run.eq_4, ha, hb]
  simp only [test, mux, Circuit.run, Op.eval_equal, Op.eval_select, Bundle.append, Bundle.map,
    View.eval, Bundle.get, Op.eval.eq_1, Val.test_flag, decide_eq_true_eq]
  have he : (x.get i).data = v.data ↔ x.get i = v :=
    ⟨fun h ↦ congrArg Val.mk h, fun h ↦ congrArg Val.data h⟩
  simp only [he]

/-- Extend the environment of references when decomposing an input tuple. -/
theorem scalar (f : Env Δ → Val t) (read : Env Γ → Env Δ)
    (refs : ∀ u, Ref Δ u → Ref Γ u)
    (h : ∀ x u i, (read x).get i = x.get (refs u i)) :
    Realizes (fun x ↦ f (read x)) := by
  classical
  induction Δ with
  | nil =>
    have hh : ∀ x, read x = .nil := by intro x; cases read x; rfl
    simp only [hh]
    exact constant _
  | cons u Δ ih =>
    let tail : Env (u :: Δ) → Env Δ := fun | .cons _ xs => xs
    have ht : ∀ x, read x = .cons (x.get (refs u .here)) (tail (read x)) := by
      intro x
      rw [← h x u .here]
      cases read x
      rfl
    have branch (v : Val u) : Realizes (fun x ↦ f (.cons v (tail (read x)))) := by
      apply ih (fun xs ↦ f (.cons v xs)) (fun x ↦ tail (read x))
        (fun a j ↦ refs a (.prev j))
      intro x a j
      rw [← h x a (.prev j)]
      cases read x
      rfl
    let _ := finiteVal u
    let _ := Fintype.ofFinite (Val u)
    have partialTable (s : Finset (Val u)) :
        ∃ b : Env Γ → Val t, Realizes b ∧
          ∀ x, x.get (refs u .here) ∈ s → b x = f (read x) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨_, constant (Γ := Γ) (t := t) ⟨0⟩, by simp⟩
      | @insert v s _ hs =>
        obtain ⟨b, hb, good⟩ := hs
        refine ⟨_, choose (refs u .here) v (branch v) hb, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        split
        next he => exact congrArg f (by rw [← he]; exact (ht x).symm)
        next he => exact good x (hx.resolve_left he)
    obtain ⟨b, hb, good⟩ := partialTable Finset.univ
    have he : b = fun x ↦ f (read x) := funext fun x ↦ good x (Finset.mem_univ _)
    exact he ▸ hb

theorem deterministic (f : Env Γ → Env Δ) :
    ∃ g : Circuit Γ Δ, g.coins = 0 ∧ ∀ x r, g.run x r = f x := by
  induction Δ with
  | nil =>
    refine ⟨.ret .nil, rfl, fun x _ ↦ ?_⟩
    cases f x
    rfl
  | cons t Δ ih =>
    let tail : Env (t :: Δ) → Env Δ := fun | .cons _ xs => xs
    obtain ⟨a, ca, ha⟩ := scalar (fun x ↦ (f x).get .here) id (fun _ i ↦ i)
      (fun _ _ _ ↦ rfl)
    obtain ⟨b, cb, hb⟩ := ih (fun x ↦ tail (f x))
    refine ⟨.parallel a b, ?_, ?_⟩
    · change b.coins + a.coins = 0
      rw [ca, cb]
    intro x r
    rw [Circuit.run.eq_4, ha, hb]
    simp only [id_eq]
    cases f x
    rfl

end Synthesis

theorem Machine.toCircuit (m : Machine Γ Δ) :
    ∃ g : Circuit Γ Δ, g.law = m.law ∧
      ∃ h : g.coins = m.coins, ∀ x r, g.run x r = m.output x (r.cast h).toFin := by
  suffices ∃ g : Circuit Γ Δ, ∃ h : g.coins = m.coins,
      ∀ x r, g.run x r = m.output x (r.cast h).toFin by
    obtain ⟨g, h, hr⟩ := this
    refine ⟨g, ?_, h, hr⟩
    suffices ∀ (n k : Nat) (eq : n = k) (f : BitVec n → Env Δ) (v : Tape k → Env Δ),
        (∀ r, f r = v (r.cast eq).toFin) →
        Fixed.law n (fun i ↦ f (BitVec.ofFin i)) = Fixed.law k v from
      funext fun x ↦ this _ _ h (g.run x) (m.output x) (hr x)
    rintro n _ rfl f v hv
    simp only [hv, BitVec.cast_eq, BitVec.toFin_ofFin]
  by_cases h : m.coins = 0
  · let z : Tape m.coins := ⟨0, Nat.two_pow_pos _⟩
    obtain ⟨g, c, hg⟩ := Synthesis.deterministic (fun x ↦ m.output x z)
    refine ⟨g, c.trans h.symm, fun x r ↦ ?_⟩
    rw [hg]
    apply congrArg (m.output x)
    apply Fin.ext
    have ht := (r.cast (c.trans h.symm)).toFin.isLt
    have hl := Nat.lt_of_lt_of_eq ht (show 2 ^ m.coins = 1 by rw [h, Nat.pow_zero])
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)).symm
  · let w : Width := ⟨m.coins, Nat.pos_of_ne_zero h⟩
    let f : Env (.bits w :: Γ) → Env Δ := fun | .cons r x => m.output x r.data.toFin
    obtain ⟨g, c, hg⟩ := Synthesis.deterministic f
    have hc : (Circuit.bind (.uniformBits w) g).coins = m.coins := by
      change g.coins + m.coins = m.coins
      rw [c, Nat.zero_add]
    refine ⟨.bind (.uniformBits w) g, hc, ?_⟩
    intro x r
    rw [Circuit.run.eq_2, hg]
    change m.output x (r.extractLsb' 0 m.coins).toFin = _
    have he : ∀ {a b : Nat} (eq : a = b) (v : BitVec a),
        v.extractLsb' 0 b = v.cast eq := by
      rintro a _ rfl v
      exact BitVec.extractLsb'_eq_self
    rw [he hc]

end SigabaNeo.Fixed
