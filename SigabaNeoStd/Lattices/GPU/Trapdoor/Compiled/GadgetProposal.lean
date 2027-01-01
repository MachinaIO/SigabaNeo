import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTail

/-!
# A single lane from the tape read to the broadcast of the winning prefix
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
  {f : ℕ → Trial.Prefix}

/-- The lane stands at the ballot with the registers of its proposal. -/
def Offered (d : Draw p) (f : ℕ → Trial.Prefix) (c : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s Ballot.site.pc (d.offered f c t)

/-- The lane stands past the selection of the winner `w`, with the results of the
selection in front of the registers of its proposal. -/
def Selected (d : Draw p) (f : ℕ → Trial.Prefix) (c w : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s Relay.site.win.next
    (Relay.site.win.results w (d.next c w) (Vote.value d.param f (lane t)) ++ d.offered f c t)

theorem offer (d : Draw p) {tape : Compiled.Tape} (a : Active t)
    (tapeValid : Read.Tape p tape) (hc : c+d.param.step ≤ Read.stop p)
    (ht : coeff t = k) (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (h : d.Start c t s) :
    ∃ z, Lane (machine p) t R M M s z blank ∧
      d.Offered (Read.prefixAt p d.param tape k c) c t z := by
  subst ht
  have move : ∀ {z : Thread},
      Lane (machine p) t (fun l => ∃ i, p.coins.field 8 i l) (machine p).init M s z blank →
        Lane (machine p) t R M M s z blank := fun run =>
    (Spec.change (a := ⟨fun _ => s,M⟩) (b := ⟨fun _ => _,M⟩) run
      ⟨fun _ _ => rfl,fun l hl => hl.elim fun i hi => agree i l hi⟩
      ⟨fun _ _ => rfl,fun _ hl => hl.elim⟩).inputs fun l hl => hl.elim fun i hi => coinRead i l hi

  unfold Start at h
  rw [ite_eq_left hc] at h
  obtain ⟨z,run,hz⟩ := Pitch.run (R := fun l => ∃ i, p.coins.field 8 i l) (N := M)
    d.ready a tapeValid (fun i l hl => ⟨i,hl⟩) hc h
  exact ⟨z,move run,hz⟩

theorem vote (d : Draw p) (ht : coeff t = k) (h : d.Offered f c t s) :
    Ballot.site.Ready (Vote.votes d.param f) (Ballot.octet k) (lane t) s :=
  Vote.ready (f := f) (c := c) (d := d.state) ht h

theorem select (d : Draw p) (hc : c+d.param.step ≤ Read.stop p) (ht : coeff t = k)
    (e : Lanes.first (Lanes.ballot (Vote.votes d.param f) 8) 8 = w)
    (h : d.Offered f c t s) :
    ∃ y, Lane (machine p) t R M M (Ballot.site.cast (Vote.votes d.param f) (Ballot.octet k) s)
        y blank ∧
      (if w = 8 then d.Start (c+8*d.param.step) t y else d.Selected f c w t y) := by

  have size : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have steps := d.param.steps
  have small : c+8*d.param.step < 2^32 := by omega
  obtain ⟨y,run,hy⟩ := Vote.select (R := R) (M := M) (N := M) (f := f) (d := d.state) ht small h
  rw [e] at hy
  by_cases hw : w = 8
  · rw [ite_eq_left hw] at hy
    obtain ⟨z,m,hz⟩ := empty (R := R) (M := M) (N := M) (d := d) hc hy
    exact ⟨z,run.before m,by rw [ite_eq_left hw]; exact hz⟩
  · rw [ite_eq_right hw] at hy
    exact ⟨y,run,by rw [ite_eq_right hw]; exact hy⟩

/-- A lane past the selection of a winner is ready for the shuffles of both halves of the
candidate. After their casts it packs the candidate of the winner and flags its own test,
is ready for the shuffle of the test, and holds `d.Sent` after the cast of the test. -/
theorem send (d : Draw p) (ht : coeff t = k) (hw : w < 8) (h : d.Selected f c w t s) :
    Relay.site.high.Ready (Relay.hi (Vote.value d.param f)) w (k%4) (lane t) s ∧
      Relay.site.low.Ready (Relay.lo (Vote.value d.param f)) w (k%4) (lane t)
        (Relay.site.high.cast (Relay.hi (Vote.value d.param f)) w s) ∧
      ∃ z, Lane (machine p) t R M M
          (Relay.site.low.cast (Relay.lo (Vote.value d.param f)) w
            (Relay.site.high.cast (Relay.hi (Vote.value d.param f)) w s)) z blank ∧
        Relay.site.test.Ready (d.codes f) w (k%4) (lane t) z ∧
        d.Sent f c w t (Relay.site.test.cast (d.codes f) w z) := by
  subst ht

  have mask : look (d.offered f c t) 132 = some (u (255*2^(coeff t%4*8))) := rfl
  have test : look (d.offered f c t) 307 = some (u (d.codes f (lane t))) := rfl
  have clean : Relay.site.Clean (d.offered f c t) := by
    intro r hr _
    change 446 ≤ r at hr
    cases e : look (d.offered f c t) r with
    | none => rfl
    | some x =>
      obtain ⟨a,ha,rfl⟩ := look_mem e
      have := Vote.below a ha
      omega
  unfold Selected at h
  exact ⟨Relay.high_ready (values := Vote.value d.param f) (l := lane t)
      Relay.fresh hw h mask,
    Relay.low_ready (values := Vote.value d.param f) (l := lane t) Relay.fresh hw h mask,
    Relay.relay (values := Vote.value d.param f) (l := lane t)
      (Relay.site_code p.base p.width) Relay.fresh (Entry.code t) (Entry.window t)
      (d.small f) hw clean h mask test⟩

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
