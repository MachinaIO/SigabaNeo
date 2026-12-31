import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTiePack

/-!
# The exact comparison of the winning lane of a tied round

When the test of the winner is a tie, the winning lane passes the guard,
loads three more words of the coin tape, runs the exact comparison on its
scratch frame and arrives at the acceptance shuffle with the Boolean of the
comparison as its offer.

`Draw.exactLane` states this for both draws of a column. It starts from the
registers `Draw.Sent` after the three relay shuffles and ends in
`Draw.Ready`, with the cursor advanced past the three tie words.

## How to use

* The lane is the winner: `Entry.lane t = w`, and its test is a tie.
* `room` says that the three tie words are on the tape.
* The lane reads the coin tape and its scratch frame. The memory `M` only
  has to agree with the launch on the coin tape, so earlier lanes may have
  written their own scratch frames.
* The final memory is `Scalar.Resolve.after` on the frame of the draw and
  the write set is that frame.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id lane coeff machine Active)
open White.Entry (look_skip)
open Sum.DecisionFirst.FP (look_mem)
open Choice (FiniteLane)
open Scalar

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M : Mem} {s : Thread}
  {f : ℕ → Word64} {c k w : ℕ}

/-- The head of a bank either answers a lookup or is skipped. -/
private theorem look_cases {a r : ℕ} {x v : UInt64} {ρ : SymRegs}
    (h : look ((a,x)::ρ) r = some v) : (a = r ∧ x = v) ∨ (a ≠ r ∧ look ρ r = some v) := by
  by_cases e : a = r
  · subst e
    rw [look,Nat.beq_refl] at h
    exact .inl ⟨rfl,Option.some.inj h⟩
  · exact .inr ⟨e,(look_skip e).symm.trans h⟩

/-- A lane that reads the launch only on the coin tape also runs on a memory
that agrees with the launch there. -/
private theorem onTape {a z : Thread}
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (run : Lane (machine p) t (fun l => ∃ i, p.coins.field 8 i l) (machine p).init M a z
      blank) :
    Lane (machine p) t R M M a z blank :=
  Spec.inputs
    (run.toSpec (x := ⟨fun _ => a,M⟩) (y := ⟨fun _ => z,M⟩) rfl rfl
      (fun l hl => by
        obtain ⟨i,hi⟩ := hl
        exact (agree i l hi).symm)
      (fun _ hl => hl.elim))
    (fun l hl => by
      obtain ⟨i,hi⟩ := hl
      exact coinRead i l hi)

private theorem mask_lt (k : ℕ) : 255*2^(k%4*8) < 2^64 :=
  (Shuffle.member_group k ▸ Shuffle.member_lt (Nat.mod_lt _ (by decide)) :
    255*2^(k%4*8) < 2^32).trans (by decide)

private theorem bit_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

/-- The relay and the proposal of the lift hide no register of the context. -/
private theorem sent₁ {values : ℕ → UInt64} {codes : ℕ → ℕ} {v : ZMod 2013265921}
    {l n : ℕ} {r : Word64} (hn : n < 194) :
    look (Relay.payload₁ values codes c w l ++ Pitch.first t v c r) n =
      look (Context.lift t v c) n := by
  simp only [Relay.payload₁,Pitch.first,Tie.offerA,List.cons_append,List.nil_append]
  repeat rw [look_skip (by omega)]

/-- The relay and the proposal of a digit agree with the context below
register 2399. -/
private theorem sent₂ {values : ℕ → UInt64} {codes : ℕ → ℕ} {i l n : ℕ} {x : ℤ}
    {r : Word64} (hn : n < 2399) :
    look (Relay.payload₂ values codes c w l ++ Pitch.second t i x c r) n =
      look (Context.digit t i x c) n := by
  by_cases h56 : n = 2256
  · subst h56
    rfl
  by_cases h60 : n = 2260
  · subst h60
    rfl
  simp only [Relay.payload₂,Pitch.second,Tie.offerB,List.cons_append,List.nil_append]
  repeat rw [look_skip (by omega)]

/-- The guard of the second copy clears two registers outside the context. -/
private theorem digit_clear {i : ℕ} {x : ℤ} :
    ∀ e ∈ Context.digit t i x c, e.1 ≠ 2288 ∧ e.1 ≠ 2315 := by
  simp [Context.digit,Reciprocal.inverted,Reciprocal.factors,Context.retained,
    Reciprocal.carried,Context.fixed,Context.destination,Entry.initial]

/-- The winning lane of a tied lift round. -/
private theorem exactLift (v : ZMod 2013265921) (tape : Compiled.Tape) (a : Active t)
    (h : (Draw.lift v).Sent f c (lane t) t s)
    (tie : Trial.verdict (Draw.lift v).param (f (lane t)) = none)
    (room : c+lane t+1+3 ≤ Read.attempts)
    (tapeValid : Read.Tape p (fun j => (tape j).val))
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (scratch : ∀ l, Depot.whole (Draw.lift v).frame t l → R l) :
    FiniteLane (machine p) t R M
      (Resolve.after (Draw.lift v).frame t
        (Trial.params (Draw.lift v).param (f (lane t))
          (Tie.tieWords tape t (c+lane t+1))) M) s
      ((Draw.lift v).Ready f (coeff t) c (lane t) (c+lane t+1+3)
        (Resolve.accept (Trial.params (Draw.lift v).param (f (lane t))
          (Tie.tieWords tape t (c+lane t+1)))) t)
      (Depot.whole (Draw.lift v).frame t) := by
  have hl := Entry.lane_lt t
  have att : Read.attempts = 896 := rfl
  have code : (Draw.lift v).codes f (lane t) = 2 := by
    unfold Draw.codes
    rw [tie]
    rfl
  have h₀ : Abs s 413 (Relay.payload₁ (Vote.value (Trial.lift v) f) ((Draw.lift v).codes f) c
      (lane t) (lane t) ++ Pitch.first t v c (f (lane t))) := h
  obtain ⟨y₁,win,h₁⟩ := Tie.Guard.win (P := machine p) (t := t) (R := R) (M := M) (N := M)
    (k := c+lane t+1) (l := lane t) (Entry.code t) (Entry.window t) room (by omega) h₀
    (by
      change some (u ((Draw.lift v).codes f (lane t))) = _
      rw [code]) rfl rfl rfl
  obtain ⟨y₂,read,h₂⟩ := Tie.first (f := fun j => (tape j).val)
    (R := fun l => ∃ i, p.coins.field 8 i l) (N := M) tapeValid a room h₁ ⟨rfl,rfl,rfl,trivial⟩
    (fun j _ l hj => ⟨_,hj⟩)
  have exact := Tie.firstRun (f := tape) (R := R) (M := M) (q := Trial.lift v)
    (r := f (lane t)) tapeValid a room (Draw.lift v).valid tie rfl rfl h₂
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ scratch
  refine FiniteLane.before win (FiniteLane.before (onTape coinRead agree read) (exact.map ?_))
  intro y sh
  have keep : ∀ r val, r < 362 → r ≠ 40 →
      look (Tie.fetched p.coins.addr (coeff t) (c+lane t+1)
        (Tie.value (fun j => (tape j).val) t (c+lane t+1)) ++
        (Tie.Guard.winner (c+lane t+1) ++
          (Relay.payload₁ (Vote.value (Trial.lift v) f) ((Draw.lift v).codes f) c
            (lane t) (lane t) ++ Pitch.first t v c (f (lane t))))) r = some val →
      y.regs r = some val.toNat := fun r val lt ne hv =>
    (sh.kept r lt ne (fun _ e => by cases e)).trans (h₂.2.2 r val hv)
  have ready : Shuffle.accept₁.Ready ((Draw.lift v).flags f (lane t)
      (Resolve.accept (Trial.params (Draw.lift v).param (f (lane t))
        (Tie.tieWords tape t (c+lane t+1))))) (lane t) (coeff t%4) (lane t) y := by
    refine Shuffle.accept₁_ready sh.safe sh.line ?_ ?_ ?_ ?_
    · unfold Draw.flags
      rw [ite_eq_left rfl]
      exact sh.operand
    · exact (keep 350 (u (lane t)) (by decide) (by decide) rfl).trans
        (congrArg some (toNat_ofNat_lt (by omega)))
    · exact keep 355 6175 (by decide) (by decide) rfl
    · exact (keep 190 (u (255*2^(coeff t%4*8))) (by decide) (by decide) rfl).trans
        (congrArg some (toNat_ofNat_lt (mask_lt _)))
  refine ⟨ready,?_⟩
  obtain ⟨safe,line,dst,-,same⟩ := Shuffle.accept₁_cast ready
  refine ⟨safe,line,fun r val hv => ?_⟩
  have hv : look ((2241,u (Resolve.accept (Trial.params (Draw.lift v).param (f (lane t))
        (Tie.tieWords tape t (c+lane t+1)))).toNat)::(193,u (c+lane t+1+3))::
      (360,u (LiftFix.lo (Trial.value (Draw.lift v).param (f (lane t)))))::
      Context.lift t v c) r = some val := hv
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₁,hv⟩
  · have small := bit_lt (Resolve.accept (Trial.params (Draw.lift v).param (f (lane t))
      (Tie.tieWords tape t (c+lane t+1))))
    refine dst.trans ?_
    unfold Draw.flags
    rw [ite_eq_left rfl,Nat.mod_eq_of_lt (by omega),toNat_ofNat_lt (by omega)]
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₂,hv⟩
  · exact (same 193 (by decide) (by decide)).trans (keep 193 _ (by decide) (by decide) rfl)
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₃,hv⟩
  · exact (same 360 (by decide) (by decide)).trans (keep 360 _ (by decide) (by decide) rfl)
  obtain ⟨e,he,rfl⟩ := look_mem hv
  have reg := Context.lift_regs e he
  refine (same e.1 (reg.1.trans (by decide)).ne (reg.1.trans (by decide)).ne).trans
    (keep e.1 val (by omega) reg.2 ?_)
  exact (Tie.fetched_keep (.inl (by omega))).trans
    ((Tie.Guard.winner_keep (Ne.symm n₂) (.inl (by omega))).trans ((sent₁ reg.1).trans hv))

/-- The winning lane of a tied digit round. -/
private theorem exactDigit (i : ℕ) (x : ℤ) (hi : i < 30) (hx : Column.Bounded (i+1) x)
    (tape : Compiled.Tape) (a : Active t)
    (h : (Draw.digit i x hi hx).Sent f c (lane t) t s)
    (tie : Trial.verdict (Draw.digit i x hi hx).param (f (lane t)) = none)
    (room : c+lane t+1+3 ≤ Read.attempts)
    (tapeValid : Read.Tape p (fun j => (tape j).val))
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (scratch : ∀ l, Depot.whole (Draw.digit i x hi hx).frame t l → R l) :
    FiniteLane (machine p) t R M
      (Resolve.after (Draw.digit i x hi hx).frame t
        (Trial.params (Draw.digit i x hi hx).param (f (lane t))
          (Tie.tieWords tape t (c+lane t+1))) M) s
      ((Draw.digit i x hi hx).Ready f (coeff t) c (lane t) (c+lane t+1+3)
        (Resolve.accept (Trial.params (Draw.digit i x hi hx).param (f (lane t))
          (Tie.tieWords tape t (c+lane t+1)))) t)
      (Depot.whole (Draw.digit i x hi hx).frame t) := by
  have hl := Entry.lane_lt t
  have att : Read.attempts = 896 := rfl
  have code : (Draw.digit i x hi hx).codes f (lane t) = 2 := by
    unfold Draw.codes
    rw [tie]
    rfl
  have h₀ : Abs s 2871 (Relay.payload₂ (Vote.value (Trial.digit i x) f)
      ((Draw.digit i x hi hx).codes f) c (lane t) (lane t) ++
      Pitch.second t i x c (f (lane t))) := h
  obtain ⟨y₁,win,h₁⟩ := Tie.Guard.win' (P := machine p) (t := t) (R := R) (M := M) (N := M)
    (k := c+lane t+1) (l := lane t) (Entry.code t) (Entry.window t) room (by omega) h₀
    (by
      change some (u ((Draw.digit i x hi hx).codes f (lane t))) = _
      rw [code]) rfl rfl rfl
  obtain ⟨y₂,read,h₂⟩ := Tie.second (f := fun j => (tape j).val)
    (R := fun l => ∃ i, p.coins.field 8 i l) (N := M) tapeValid a room h₁ ⟨rfl,rfl,rfl,trivial⟩
    (fun j _ l hj => ⟨_,hj⟩)
  have exact := Tie.secondRun (f := tape) (R := R) (M := M) (q := Trial.digit i x)
    (r := f (lane t)) tapeValid a room (Draw.digit i x hi hx).valid tie h₂
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ rfl scratch
  refine FiniteLane.before win (FiniteLane.before (onTape coinRead agree read) (exact.map ?_))
  rintro y ⟨sh,cursor⟩
  have keep : ∀ r val, r < 2570 → r ≠ 40 → r ≠ 193 →
      look (Tie.fetched' p.coins.addr (coeff t) (c+lane t+1)
        (Tie.value (fun j => (tape j).val) t (c+lane t+1)) ++
        (Tie.Guard.winner' (c+lane t+1) ++
          (Relay.payload₂ (Vote.value (Trial.digit i x) f) ((Draw.digit i x hi hx).codes f) c
            (lane t) (lane t) ++ Pitch.second t i x c (f (lane t))))) r = some val →
      y.regs r = some val.toNat := fun r val lt ne side hv =>
    (sh.kept r lt ne (fun _ e => by
      cases e
      exact side)).trans (h₂.2.2 r val hv)
  have ready : Shuffle.accept₂.Ready ((Draw.digit i x hi hx).flags f (lane t)
      (Resolve.accept (Trial.params (Draw.digit i x hi hx).param (f (lane t))
        (Tie.tieWords tape t (c+lane t+1))))) (lane t) (coeff t%4) (lane t) y := by
    refine Shuffle.accept₂_ready sh.safe sh.line ?_ ?_ ?_ ?_
    · unfold Draw.flags
      rw [ite_eq_left rfl]
      exact sh.operand
    · exact (keep 2558 (u (lane t)) (by decide) (by decide) (by decide) rfl).trans
        (congrArg some (toNat_ofNat_lt (by omega)))
    · exact keep 2563 6175 (by decide) (by decide) (by decide) rfl
    · exact (keep 190 (u (255*2^(coeff t%4*8))) (by decide) (by decide) (by decide) rfl).trans
        (congrArg some (toNat_ofNat_lt (mask_lt _)))
  refine ⟨ready,?_⟩
  obtain ⟨safe,line,dst,-,same⟩ := Shuffle.accept₂_cast ready
  refine ⟨safe,line,fun r val hv => ?_⟩
  have hv : look ((4451,u (Resolve.accept (Trial.params (Draw.digit i x hi hx).param
        (f (lane t)) (Tie.tieWords tape t (c+lane t+1)))).toNat)::(193,u (c+lane t+1+3))::
      (2568,u (LiftFix.lo (Trial.value (Draw.digit i x hi hx).param (f (lane t)))))::
      Context.digit t i x c) r = some val := hv
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₁,hv⟩
  · have small := bit_lt (Resolve.accept (Trial.params (Draw.digit i x hi hx).param
      (f (lane t)) (Tie.tieWords tape t (c+lane t+1))))
    refine dst.trans ?_
    unfold Draw.flags
    rw [ite_eq_left rfl,Nat.mod_eq_of_lt (by omega),toNat_ofNat_lt (by omega)]
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₂,hv⟩
  · exact (same 193 (by decide) (by decide)).trans
      (cursor.trans (congrArg some (toNat_ofNat_lt (by omega)).symm))
  rcases look_cases hv with ⟨rfl,rfl⟩ | ⟨n₃,hv⟩
  · exact (same 2568 (by decide) (by decide)).trans
      (keep 2568 _ (by decide) (by decide) (by decide) rfl)
  obtain ⟨e,he,rfl⟩ := look_mem hv
  have reg := Context.digit_regs e he
  have clear := digit_clear e he
  refine (same e.1 (reg.1.trans (by decide)).ne (reg.1.trans (by decide)).ne).trans
    (keep e.1 val (by omega) reg.2 (Ne.symm n₂) ?_)
  exact (Tie.fetched'_keep (.inl (by omega))).trans
    ((Tie.Guard.winner'_keep (Ne.symm n₂) clear.1 clear.2 (.inl (by omega))).trans
      ((sent₂ reg.1).trans hv))

/-- The winning lane of a tied round passes the guard, loads its three tie
words, runs the exact comparison on its scratch frame and arrives at the
acceptance shuffle. Its offer is the Boolean of the comparison and its cursor
is past the tie words. -/
theorem exactLane (d : Draw) (f : ℕ → Word64) (tape : Compiled.Tape)
    (ht : coeff t = k) (hl : lane t = w) (a : Active t) (hw : w < 8)
    (h : d.Sent f c w t s) (tie : Trial.verdict d.param (f w) = none)
    (room : c+w+1+3 ≤ Read.attempts)
    (tapeValid : Read.Tape p (fun j => (tape j).val))
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (scratch : ∀ l, Depot.whole d.frame t l → R l) :
    FiniteLane (machine p) t R M
      (Resolve.after d.frame t
        (Trial.params d.param (f w) (Tie.tieWords tape t (c+w+1))) M) s
      (d.Ready f k c w (c+w+1+3)
        (Resolve.accept (Trial.params d.param (f w) (Tie.tieWords tape t (c+w+1)))) t)
      (Depot.whole d.frame t) := by
  subst ht hl
  cases d with
  | lift v => exact exactLift v tape a h tie room tapeValid coinRead agree scratch
  | digit i x hi hx =>
    exact exactDigit i x hi hx tape a h tie room tapeValid coinRead agree scratch

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
