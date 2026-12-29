import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.Prog.WordModBlocks
import SigabaNeo.Trusted.Program

/-!
# Helpers for implementations of Components on tape programs

* Bit strings: `ofBitsBE_eq_bitsVal` (the value used by `SigabaNeo.Program`), `bitsBE_one`.
* Stores as lists: `maxLen_ofList_le`, `le_maxLen_ofList`.
* Sizes: `clog_le_size`, `size_le_clog`, relating the bit length of a parameter on its tape to
  the size expression `⌈log₂ ·⌉`.
* Public tapes: `primAgree` and `primAgree_sound`, a decidable sufficient condition for a
  primitive to keep stores agreeing on the public tapes; tactic `obp_tac`.
-/

namespace SigabaNeo.ComponentMachines

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-! ### Bit strings -/

theorem foldl_ofBits (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b => 2 * acc + b.toNat) a = a * 2 ^ bs.length + bitsVal bs := by
  induction bs generalizing a with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, bitsVal, List.length_cons, pow_succ]
    ring

theorem ofBitsBE_eq_bitsVal (bs : List Bool) : Program.ofBitsBE bs = bitsVal bs := by
  simp [Program.ofBitsBE, foldl_ofBits]

/-- A word of `w` bits is the encoding of its value. -/
theorem bitsBE_bitsVal {l : List Bool} {w : ℕ} (hl : l.length = w) :
    Circuit.Component.bitsBE w (bitsVal l) = l :=
  (eq_bitsBE hl rfl).symm

theorem bitsBE_one {x : ℕ} (hx : x < 2) : Circuit.Component.bitsBE 1 x = [x != 0] := by
  interval_cases x <;> rfl

theorem bitsVal_bitsBE_size (n : ℕ) : bitsVal (Circuit.Component.bitsBE (Nat.size n) n) = n := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt (Nat.lt_size_self n)]

/-! ### Stores as lists -/

theorem maxLen_ofList_le {l : List (List Bool)} {L : ℕ} (h : ∀ x ∈ l, x.length ≤ L) :
    maxLen (ofList l : Store k) ≤ L := by
  refine (maxLen_le_iff _ _).mpr fun i => ?_
  simp only [ofList_apply, List.getD_eq_getElem?_getD]
  cases hi : l[i.val]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

theorem le_maxLen_ofList (l : List (List Bool)) (i : Fin k) :
    (l.getD i.val []).length ≤ maxLen (ofList l : Store k) :=
  length_le_maxLen (ofList l : Store k) i

/-! ### Sizes -/

theorem clog_le_size (n : ℕ) : Nat.clog 2 n ≤ Nat.size n :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self n).le

theorem size_le_clog (n : ℕ) : Nat.size n ≤ Nat.clog 2 n + 1 := by
  rw [Nat.size_le]
  calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    _ < 2 ^ (Nat.clog 2 n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-! ### Primitives on public tapes -/

/-- A sufficient condition for a primitive to keep stores agreeing on the public tapes `P`: a
public tape is written only from public tapes. -/
def primAgree (P : Finset (Fin k)) : Prim k → Prop
  | .clear _ | .tail _ | .cons _ _ | .snoc _ _ => True
  | .copy i j | .carry _ i j | .consHead i j | .snocHead i j => i ∈ P → j ∈ P
  | .pop i j => j ∈ P → i ∈ P
  | .eq i j f => f ∈ P → i ∈ P ∧ j ∈ P

instance (P : Finset (Fin k)) (p : Prim k) : Decidable (primAgree P p) := by
  cases p <;> simp only [primAgree] <;> infer_instance

theorem primAgree_sound {P : Finset (Fin k)} {p : Prim k} (hp : primAgree P p) :
    ∀ s s', Agree P s s' → Agree P (p.apply s) (p.apply s') := by
  intro s s' hs
  refine ⟨Prim.sameLens_apply rfl hs.1, fun t ht => ?_⟩
  have e := hs.2
  cases p with
  | clear i => by_cases h : t = i <;> simp [Prim.apply, h, e t ht]
  | tail i => by_cases h : t = i <;> simp_all [Prim.apply]
  | cons i b => by_cases h : t = i <;> simp_all [Prim.apply]
  | snoc i b => by_cases h : t = i <;> simp_all [Prim.apply]
  | copy i j => by_cases h : t = i <;> simp_all [Prim.apply, primAgree]
  | carry f i j => by_cases h : t = i <;> simp_all [Prim.apply, primAgree]
  | consHead i j => by_cases h : t = i <;> simp_all [Prim.apply, primAgree]
  | snocHead i j => by_cases h : t = i <;> simp_all [Prim.apply, primAgree]
  | pop i j =>
    by_cases h : t = j
    · subst h; simp_all [Prim.apply, primAgree]
    · by_cases h' : t = i <;> simp_all [Prim.apply, primAgree]
  | eq i j f => by_cases h : t = f <;> simp_all [Prim.apply, primAgree]

theorem ObP.prim' {P : Finset (Fin k)} {p : Prim k} (hp : primAgree P p) : ObP P (.prim p) :=
  .prim p (primAgree_sound hp)

/-- Prove `ObP P p` for a program whose bit branches are all on public tapes. -/
macro "obp_tac" : tactic => `(tactic| (repeat' first
  | exact ObP.prim' (by decide)
  | apply ObP.seq
  | apply ObP.loop
  | apply ObP.ifBlank
  | (apply ObP.ifBitP _ (by decide))))

/-! ### Implementations from programs

The machine of an implementation is that of `relay component p` (`implements_prog`), whose time is
within a constant factor of the time of `p` when every path of `p` starts with a primitive
(`Prog.charges`): the copies of `relay` sweep words at most twice as long as those `p` starts
from, lengthened by at most its time. -/

theorem exactTime_relay_le_mul (component : Circuit.Component) {p : Prog k} (hch : p.charges = true)
    (s : Store k) :
    exactTime (relay component p) s ≤ (5 * component.outputs.length + 1) * exactTime p s := by
  have h1 := exactTime_relay_le component p s
  have h2 := maxLen_run_le_add p s
  have h3 := maxLen_le_exactTime p hch s
  have h4 : component.outputs.length * (2 * maxLen (run p s) + 3) ≤
      component.outputs.length * (5 * exactTime p s) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- `tight` for `relay component p`, from that for `p`. -/
theorem tight_relay (component : Circuit.Component) {T T' : List ℕ → ℕ} (cost : Circuit.Size) (c : ℕ)
    (hle : ∀ ps, T ps ≤ T' ps) (hge : ∀ ps, T' ps ≤ c * T ps)
    (h : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      T ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧ cost.eval 0 (component.env ps) ≤ C * T ps) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      T' ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧ cost.eval 0 (component.env ps) ≤ C * T' ps := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨(c + 1) * C, by positivity, fun ps hps => ⟨?_, ?_⟩⟩
  · have := (h ps hps).1
    have := hge ps
    calc T' ps ≤ c * T ps := this
      _ ≤ c * (C * (cost.eval 0 (component.env ps) + 1)) := Nat.mul_le_mul_left _ (h ps hps).1
      _ ≤ (c + 1) * C * (cost.eval 0 (component.env ps) + 1) := by nlinarith
  · calc cost.eval 0 (component.env ps) ≤ C * T ps := (h ps hps).2
      _ ≤ C * T' ps := Nat.mul_le_mul_left _ (hle ps)
      _ ≤ (c + 1) * C * T' ps := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- **An implementation from a program** `p` writing the outputs on the first tapes, given the
two-sided bound for `p`. -/
def progImpl (component : Circuit.Component) (hshape : component.OutputsShaped) {k : ℕ} (p : Prog k) (cost : Circuit.Size)
    (himpl : (toComponent (progM (relay component p))).Implements component
      fun ps => exactTime (relay component p) (canon component k ps))
    (hch : p.charges = true)
    (htight : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      exactTime p (canon component k ps) ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
        cost.eval 0 (component.env ps) ≤ C * exactTime p (canon component k ps))
    (htapes : component.requiredTapes ≤ k := by decide) : Circuit.Impl component where
  label := "tm"
  cost := cost
  steps ps := exactTime (relay component p) (canon component k ps)
  size := 6 * (relay component p).size * 3 ^ k * Circuit.ComponentMachine.entryBits k (relay component p).size
  shaped := hshape
  machine := ⟨_, himpl, htapes, by rw [descLen_toComponent, card_state]⟩
  tight := tight_relay component cost _ (fun ps => le_exactTime_relay component p _)
    (fun ps => exactTime_relay_le_mul component hch _) htight

/-- **An implementation of a randomized Component** from `pre`, the coins and `post`, given the two-sided
bound for `post` writing the outputs on the first tapes. -/
def coinsImpl (component : Circuit.Component) (hshape : component.OutputsShaped) {k : ℕ} (pre : Prog k) (r t : Fin k) (post : Prog k)
    (cost : Circuit.Size)
    (himpl : (toComponent (coinsMachine pre r t (relay component post))).Implements component
      (coinsSteps component pre r t (relay component post)))
    (hch : post.charges = true)
    (htight : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      coinsSteps component pre r t post ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
        cost.eval 0 (component.env ps) ≤ C * coinsSteps component pre r t post ps)
    (htapes : component.requiredTapes ≤ k := by decide) : Circuit.Impl component where
  label := "tm"
  cost := cost
  steps := coinsSteps component pre r t (relay component post)
  size := 6 * (pre.size + (2 + (relay component post).size)) * 3 ^ k *
    Circuit.ComponentMachine.entryBits k (pre.size + (2 + (relay component post).size))
  shaped := hshape
  machine := ⟨_, himpl, htapes, by
    rw [descLen_toComponent]
    simp [Fintype.card_sum, card_state]⟩
  tight := tight_relay component cost (5 * component.outputs.length + 1)
    (fun ps => by
      unfold coinsSteps
      have := le_exactTime_relay component post (Function.update (run pre (canon component k ps)) r
        (List.replicate (component.randAt ps) false))
      omega)
    (fun ps => by
      unfold coinsSteps
      have := exactTime_relay_le_mul component hch (Function.update (run pre (canon component k ps)) r
        (List.replicate (component.randAt ps) false))
      nlinarith)
    htight

end SigabaNeo.ComponentMachines
