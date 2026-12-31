import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cursor

/-!
# Retries for one gadget coefficient

The loop carries the dynamic queue and the center numerator. When it
finds an accepted draw it returns the coefficient and the unused queue.
No branch duplicates the rest of the column.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib.Probability
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes
open scoped ENNReal

variable {C : Context} {r : C.Input} {m n k h : ℕ} {u : Cursor} {α : Type}

abbrev Packet (C : Context) (n : ℕ) := Word C (129+n)

def enough (h : ℕ) (a : Word C n) (z : Word C 130) : Flag C :=
  (hasWords a (stepWords h)).and ((isSet z 129).inv.or (hasWords a (stepWords h+3)))

def consume (h : ℕ) (a : Word C n) (z : Word C 130) : Word C n :=
  Word.choose (isSet z 129) (advance a 65 (stepWords h+3)) (advance a 65 (stepWords h))

theorem enough_eq {a : Word C n} {z : Word C 130} {v : Option ℤ × Bool}
    (ha : OnTape (a.bits r) u) (hz : z.bits r = answer v) (h : ℕ) :
    (enough h a z).test r = true ↔ cost h v ≤ u.left := by
  have hp : 0 < stepWords h := by unfold stepWords; split <;> decide
  rw [enough, Flag.test_and, Flag.test_or, Flag.test_inv, tie_eq hz,
    Bool.and_eq_true, Bool.or_eq_true, hasWords_eq ha hp, hasWords_eq ha (by omega), cost]
  cases v.2 <;> simp
  omega

theorem consume_eq {a : Word C n} {z : Word C 130} {v : Option ℤ × Bool}
    (ha : OnTape (a.bits r) u) (hz : z.bits r = answer v) (h : ℕ) :
    OnTape ((consume h a z).bits r) (u.skip (cost h v)) := by
  rw [consume, Word.bits_choose, tie_eq hz, cost]
  cases v.2
  · exact ha.skip (stepWords h)
  · exact ha.skip (stepWords h+3)

private def follow (h : ℕ) (again : Word C 128 → Word C n → Packet C n)
    (u : Word C (128+n)) (z : Word C 130) : Packet C n :=
  let w := u.slice 0 n
  let tail := consume h w z
  let found := ((Word.constant 1 1).cat (payload z)).cat tail
  Word.choose (enough h w z)
    (Word.choose (isSet z 128) found (again (u.slice n 128) tail)) (.constant _ 0)

def seek (h : ℕ) (e : Shape) : ℕ → {C : Context} → Word C 128 → Word C n → Packet C n
  | 0, _, _, _ => .constant _ 0
  | fuel+1, _, x, a =>
    (x.cat a).share (readDraw h e x a) (follow h (seek h e fuel))

inductive Chosen (trial : PMF (Option ℤ)) (go : ℤ → Cursor → Option α) :
    BitVec (129+n) → Option α → Prop
  | none : Chosen trial go 0 none
  | some {z : ℤ} {c : Cursor} {v : BitVec n} (hz : some z ∈ trial.support) (hv : OnTape v c) :
    Chosen trial go ((BitVec.ofBool true ++ BitVec.ofInt 128 z) ++ v) (go z c)

variable {s c : ℝ} {f : Source s c h} {e : Shape} {x : ℤ}

theorem seek_eq (p : Scale s h) (he : Ready f e x) (hw : stepWords h ≤ m)
    {next : ℤ → Plan α k} (rest : ∀ z, Script (1/2^18) m (next z))
    {a : Word C n} {t : Word C 128} (ht : t.bits r = BitVec.ofInt 128 x)
    (ha : OnTape (a.bits r) u) (fuel : ℕ) (hu : u.left ≤ fuel) :
    Chosen (@Geometric.proposal s c h p.ne) (fun z v ↦ v.run (rest z))
      ((seek h e fuel t a).bits r) (u.run (.step (slot f p he.fits hw) rest)) := by
  let := p.ne
  induction fuel generalizing C u with
  | zero =>
    rw [seek, Word.bits_constant, Cursor.short _ _ _ (by
      change u.left < stepWords h
      unfold stepWords
      split <;> omega)]
    exact .none
  | succ fuel ih =>
    rw [seek, run_reading]
    obtain ⟨D,y,v,z,hv,hz,hs⟩ :=
      share_view (t.cat a) (readDraw h e t a) (follow h (seek h e fuel)) r
    have ht' : (v.slice n 128).bits y = t.bits r := by
      rw [Word.bits_slice, hv, Word.bits_cat, BitVec.extractLsb'_append_eq_left]
    have hw'' : OnTape ((v.slice 0 n).bits y) u := by
      rw [Word.bits_slice, hv, Word.bits_cat, BitVec.extractLsb'_append_eq_right]
      exact ha
    have hz' := hz.trans (readDraw_eq he ht ha)
    rw [hs]
    unfold follow
    rw [Word.bits_choose]
    by_cases hl : cost h (reading f u) ≤ u.left
    · rw [ite_eq_left ((enough_eq hw'' hz' h).2 hl), ite_eq_left hl, Word.bits_choose,
        yes_eq hz']
      have htail := consume_eq hw'' hz' h
      have hc : (u.skip (cost h (reading f u))).left ≤ fuel := by
        rw [Cursor.left_skip]
        have := cost_pos h (reading f u)
        omega
      cases hv : (reading f u).1 with
      | none =>
        rw [ite_eq_right (by decide)]
        exact ih (ht'.trans ht) htail hc
      | some j =>
        have hmem := reading_support p he.fits u
        rw [hv] at hmem
        rw [Option.isSome_some, ite_eq_left rfl, Word.bits_cat, Word.bits_cat, Word.bits_constant,
          payload_eq hz', hv]
        exact Chosen.some hmem htail
    · rw [ite_eq_right (mt (enough_eq hw'' hz' h).mp hl), ite_eq_right hl, Word.bits_constant]
      exact .none

def continueWith (v : Packet C n) (side : Word C k)
    (rest : {D : Context} → Word D k → Word D 128 → Word D n → Result D m) : Result C m :=
  v.share side fun a t ↦
    let x := a.slice n 129
    Word.choose (isSet x 128) (rest t (x.slice 0 128) (a.slice 0 n)) (halt m false)

theorem Chosen.resume {l : ℕ} {trial : PMF (Option ℤ)} {go : ℤ → Cursor → Option α}
    {v : Packet C n} {out : Option α} (h : Chosen trial go (v.bits r) out)
    (side : Word C k) (f : ZV l → α)
    (rest : {D : Context} → Word D k → Word D 128 → Word D n → Result D m)
    (step : ∀ {D : Context} (s : D.Input) (t : Word D k) (x : Word D 128) (w : Word D n)
      (z : ℤ) (c : Cursor), t.bits s = side.bits r → x.bits s = BitVec.ofInt 128 z →
      OnTape (w.bits s) c → Option.some z ∈ trial.support → Stores s (rest t x w) f (go z c)) :
    Stores r (continueWith v side rest) f out := by
  unfold continueWith
  obtain ⟨D,s,a,t,ha,ht,he⟩ := share_view v side
    (fun a t ↦ Word.choose (isSet (a.slice n 129) 128)
      (rest t ((a.slice n 129).slice 0 128) (a.slice 0 n)) (halt m false)) r
  refine Stores.transport ?_ he
  rw [← ha] at h
  generalize hz : a.bits s = b at h
  cases h with
  | none =>
    apply (failed m s f).transport
    rw [Word.bits_choose, isSet_eq, slice_nat, hz]
    simp
  | @some z c u hmem hu =>
    have hx : ((a.slice n 129).slice 0 128).bits s = BitVec.ofInt 128 z := by
      rw [Word.bits_slice, Word.bits_slice, hz, BitVec.extractLsb'_append_eq_left,
        BitVec.extractLsb'_append_eq_right]
    have hw : OnTape ((a.slice 0 n).bits s) c := by
      rw [Word.bits_slice, hz, BitVec.extractLsb'_append_eq_right]
      exact hu
    apply (step s t _ _ z c ht hx hw hmem).transport
    rw [Word.bits_choose, isSet_eq, Word.bits_slice, hz, BitVec.extractLsb'_append_eq_left,
      BitVec.testBit_toNat, BitVec.getLsbD_append, ite_eq_right (by decide : ¬128 < 128)]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
