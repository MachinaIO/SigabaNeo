import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw

/-!
# One lane of a scalar draw, from the tape read to the relay of the winner

`GadgetDraw` names the two scalar draws of a column. This file states the first half of a
round of either draw for one lane, uniformly in the draw `d`.

* `Offered d f c t s` holds when the lane stands at the ballot with the registers of the
  proposal for its tape word `f (lane t)`.
* `Selected d f c w t s` holds when the lane stands at the shuffle of the high half with
  the results of the selection of the winner `w` in front of those registers.
* `offer` runs the read, the candidate and the screen from `d.Start c t s`. The memory `M`
  only has to agree with the initial memory on the coin allocation, and the read set only
  has to cover that allocation.
* `vote` gives the raw facts of the ballot.
* `select` runs the selection after the cast of the ballot. A group without a vote starts
  the next round at the cursor `c+8`.
* `send` gives the readiness for the shuffles of both halves, runs the three local
  instructions and gives the readiness for the shuffle of the test together with `d.Sent`
  after its cast.
* `ballot_code`, `win_code`, `relay_code`, `high_code`, `low_code` and `test_code` locate
  the sites in the decoded body.

Every lane writes no memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane Active)
open Sum.DecisionFirst.FP (look_mem)

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M : Mem} {s : Thread} {k c w : ℕ}
  {f : ℕ → Word64}

/-- The lane stands at the ballot with the registers of its proposal. -/
def Offered (d : Draw) (f : ℕ → Word64) (c : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s d.ballot.pc (d.offered f c t)

/-- The lane stands past the selection of the winner `w`, with the results of the
selection in front of the registers of its proposal. -/
def Selected (d : Draw) (f : ℕ → Word64) (c w : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s d.relay.win.next
    (d.relay.win.results w c (Vote.value d.param f (lane t)) ++ d.offered f c t)

/-! ## The sites in the decoded body -/

theorem ballot_code (d : Draw) : d.ballot.Code gadget_kernel.body := by
  cases d
  exacts [Ballot.first_code,Ballot.second_code]

theorem win_code (d : Draw) : d.relay.win.Code gadget_kernel.body := by
  cases d
  exacts [Winner.first_code,Winner.second_code]

theorem relay_code (d : Draw) : d.relay.Code gadget_kernel.body := by
  cases d
  exacts [Relay.first_code,Relay.second_code]

theorem relay_fresh (d : Draw) : d.relay.Fresh := by
  cases d
  exacts [Relay.first_fresh,Relay.second_fresh]

theorem high_code (d : Draw) : d.relay.high.Code gadget_kernel.body := by
  cases d
  exacts [Shuffle.high₁_code,Shuffle.high₂_code]

theorem low_code (d : Draw) : d.relay.low.Code gadget_kernel.body := by
  cases d
  exacts [Shuffle.low₁_code,Shuffle.low₂_code]

theorem test_code (d : Draw) : d.relay.test.Code gadget_kernel.body := by
  cases d
  exacts [Shuffle.test₁_code,Shuffle.test₂_code]

/-! ## The proposal -/

/-- A round that starts below the end of the tape reads the tape word of the lane, forms
the candidate and screens it. The lane arrives at the ballot with the proposal for the
words of its coefficient from the cursor on. -/
theorem offer (d : Draw) {tape : Compiled.Tape} (a : Active t)
    (tapeValid : Read.Tape p (fun j => (tape j).val)) (hc : c < Read.attempts)
    (ht : coeff t = k) (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (h : d.Start c t s) :
    ∃ z, Lane (machine p) t R M M s z blank ∧
      d.Offered (fun l => Column.words tape k (c+l)) c t z := by
  subst ht
  have move : ∀ {z : Thread},
      Lane (machine p) t (fun l => ∃ i, p.coins.field 8 i l) (machine p).init M s z blank →
        Lane (machine p) t R M M s z blank := fun run =>
    (Spec.change (a := ⟨fun _ => s,M⟩) (b := ⟨fun _ => _,M⟩) run
      ⟨fun _ _ => rfl,fun l hl => hl.elim fun i hi => agree i l hi⟩
      ⟨fun _ _ => rfl,fun _ hl => hl.elim⟩).inputs fun l hl => hl.elim fun i hi => coinRead i l hi
  cases d with
  | lift v =>
    have hs : Tail.liftNext t v c s := h
    unfold Tail.liftNext at hs
    rw [ite_eq_left hc] at hs
    obtain ⟨z,run,hz⟩ := Pitch.lift (R := fun l => ∃ i, p.coins.field 8 i l) (N := M)
      tapeValid a hc hs (fun _ l hl => ⟨_,hl⟩)
    exact ⟨z,move run,hz⟩
  | digit i x hi hx =>
    have hs : Tail.digitNext t i x c s := h
    unfold Tail.digitNext at hs
    rw [ite_eq_left hc] at hs
    obtain ⟨z,run,hz⟩ := Pitch.digit (R := fun l => ∃ i, p.coins.field 8 i l) (N := M)
      tapeValid a hc hi hx hs (fun _ l hl => ⟨_,hl⟩)
    exact ⟨z,move run,hz⟩

/-! ## The ballot -/

/-- A lane with a proposal holds the raw facts of the ballot. -/
theorem vote (d : Draw) (ht : coeff t = k) (h : d.Offered f c t s) :
    d.ballot.Ready (Vote.votes d.param f) (Ballot.octet k) (lane t) s := by
  cases d with
  | lift v => exact Vote.ready₁ (f := f) (c := c) ht h
  | digit i x hi hx => exact Vote.ready₂ (f := f) (c := c) ht h

/-- After the cast of the ballot the lane selects the first voting lane `w` of its group.
Without a vote it starts the next round eight words further. -/
theorem select (d : Draw) (hc : c < Read.attempts) (ht : coeff t = k)
    (e : Lanes.first (Lanes.ballot (Vote.votes d.param f) 8) 8 = w)
    (h : d.Offered f c t s) :
    ∃ y, Lane (machine p) t R M M (d.ballot.cast (Vote.votes d.param f) (Ballot.octet k) s)
        y blank ∧
      (if w = 8 then d.Start (c+8) t y else d.Selected f c w t y) := by
  subst e
  have small : c+8 < 2^32 := by
    unfold Read.attempts at hc
    omega
  cases d with
  | lift v =>
    obtain ⟨y,run,hy⟩ := Vote.select₁ (R := R) (M := M) (N := M) (f := f) ht small h
    have hy : if Lanes.first (Lanes.ballot (Vote.votes (Draw.lift v).param f) 8) 8 = 8
        then Abs y 2489 (Context.lift t v c)
        else (Draw.lift v).Selected f c
          (Lanes.first (Lanes.ballot (Vote.votes (Draw.lift v).param f) 8) 8) t y := hy
    by_cases hw : Lanes.first (Lanes.ballot (Vote.votes (Draw.lift v).param f) 8) 8 = 8
    · rw [ite_eq_left hw] at hy
      obtain ⟨z,next,hz⟩ := Tail.empty₁ (R := R) (M := M) (N := M) hc hy
      refine ⟨z,run.before next,?_⟩
      rw [ite_eq_left hw]
      exact hz
    · rw [ite_eq_right hw] at hy
      refine ⟨y,run,?_⟩
      rw [ite_eq_right hw]
      exact hy
  | digit i x hi hx =>
    obtain ⟨y,run,hy⟩ := Vote.select₂ (R := R) (M := M) (N := M) (f := f) ht small h
    have hy : if Lanes.first (Lanes.ballot (Vote.votes (Draw.digit i x hi hx).param f) 8) 8 = 8
        then Abs y 4955 (Context.digit t i x c)
        else (Draw.digit i x hi hx).Selected f c
          (Lanes.first (Lanes.ballot (Vote.votes (Draw.digit i x hi hx).param f) 8) 8) t y := hy
    by_cases hw :
        Lanes.first (Lanes.ballot (Vote.votes (Draw.digit i x hi hx).param f) 8) 8 = 8
    · rw [ite_eq_left hw] at hy
      obtain ⟨z,next,hz⟩ := Tail.empty₂ (R := R) (M := M) (N := M) hc hy
      refine ⟨z,run.before next,?_⟩
      rw [ite_eq_left hw]
      exact hz
    · rw [ite_eq_right hw] at hy
      refine ⟨y,run,?_⟩
      rw [ite_eq_right hw]
      exact hy

/-! ## The relay -/

private theorem first_none {v : ZMod 2013265921} {r : Word64} {n : ℕ} (hn : 345 ≤ n) :
    look (Pitch.first t v c r) n = none := by
  cases h : look (Pitch.first t v c r) n with
  | none => rfl
  | some a =>
    obtain ⟨e,he,rfl⟩ := look_mem h
    simp only [Pitch.first,Tie.offerA,List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | (rfl | rfl | rfl | rfl | rfl) | he
    iterate 7 (dsimp only at hn; omega)
    have := (Context.lift_regs e he).1
    omega

private theorem second_none {i : ℕ} {x : ℤ} {r : Word64} {n : ℕ} (hn : 2553 ≤ n) :
    look (Pitch.second t i x c r) n = none := by
  cases h : look (Pitch.second t i x c r) n with
  | none => rfl
  | some a =>
    obtain ⟨e,he,rfl⟩ := look_mem h
    simp only [Pitch.second,Tie.offerB,List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he
    iterate 9 (dsimp only at hn; omega)
    have := (Context.digit_regs e he).1
    omega

/-- A lane past the selection of a winner is ready for the shuffles of both halves of the
candidate. After their casts it packs the candidate of the winner and flags its own test,
is ready for the shuffle of the test, and holds `d.Sent` after the cast of the test. -/
theorem send (d : Draw) (ht : coeff t = k) (hw : w < 8) (h : d.Selected f c w t s) :
    d.relay.high.Ready (Relay.hi (Vote.value d.param f)) w (k%4) (lane t) s ∧
      d.relay.low.Ready (Relay.lo (Vote.value d.param f)) w (k%4) (lane t)
        (d.relay.high.cast (Relay.hi (Vote.value d.param f)) w s) ∧
      ∃ z, Lane (machine p) t R M M
          (d.relay.low.cast (Relay.lo (Vote.value d.param f)) w
            (d.relay.high.cast (Relay.hi (Vote.value d.param f)) w s)) z blank ∧
        d.relay.test.Ready (d.codes f) w (k%4) (lane t) z ∧
        d.Sent f c w t (d.relay.test.cast (d.codes f) w z) := by
  subst ht
  cases d with
  | lift v =>
    have mask : look (Pitch.first t v c (f (lane t))) 190 =
        some (u (255*2^(coeff t%4*8))) := rfl
    have test : look (Pitch.first t v c (f (lane t))) 208 =
        some (u ((Draw.lift v).codes f (lane t))) := rfl
    exact Relay.stage₁ (values := Vote.value (Trial.lift v) f) (i := t) (l := lane t)
      ((Draw.lift v).small f) hw (fun _ hn => first_none hn) h mask test
  | digit i x hi hx =>
    have mask : look (Pitch.second t i x c (f (lane t))) 190 =
        some (u (255*2^(coeff t%4*8))) := rfl
    have test : look (Pitch.second t i x c (f (lane t))) 2414 =
        some (u ((Draw.digit i x hi hx).codes f (lane t))) := rfl
    exact Relay.stage₂ (values := Vote.value (Trial.digit i x) f) (i := t) (l := lane t)
      ((Draw.digit i x hi hx).small f) hw (fun _ hn => second_none hn) h mask test

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
