import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResolveRun

/-!
# The acceptance shuffle, including the lanes bypassing the exact comparison
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Entry (Params Id machine lane coeff Active)
open LiftFix (lo)
open Distance.Trace (enter push)
open Sum.DecisionFirst.FP (look_mem)

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs}
  {f : ℕ → Trial.Prefix} {k c w n : ℕ} {b : Bool} {d : Draw p}

theorem shared_regs : ∀ e ∈ d.shared f w t, e.1 < 455 ∧ e.1 ≠ 145 ∧ e.1 ≠ 142 := by
  simp [shared,Context.kept,Context.steady,Context.fixed,Context.complete,
    Context.destination,Entry.initial]

/-- Rejoin all lanes at the acceptance shuffle. Only the flag and cursor
are allowed to change during the comparison. -/
theorem finish {pc : ℕ} {z : Thread} (hw : w < 8) (ht : coeff t = k)
    (hn : n ≤ Read.stop p) (hs : Abs s pc (d.shared f w t))
    (safe : z.fault = false) (line : z.pc = 2606)
    (src : z.regs 2341 = some (d.flags f w b (lane t)))
    (cur : z.regs 142 = some n)
    (keep : ∀ r < 455, r ≠ 145 → r ≠ 142 → z.regs r = s.regs r) :
    d.Ready f k w n b t z := by
  subst ht
  have bit : d.flags f w b (lane t) < 2^64 := by
    unfold flags
    split
    · cases b <;> decide
    split <;> decide
  have bound : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have hz : Abs z 2606 ((2341,u (d.flags f w b (lane t)))::(142,u n)::d.shared f w t) := by
    refine ⟨safe,line,fun r v hv => ?_⟩
    rcases White.Offer.look_cons hv with ⟨rfl,rfl⟩|hv
    · exact src.trans (congrArg some (toNat_ofNat_lt bit).symm)
    rcases White.Offer.look_cons hv with ⟨rfl,rfl⟩|hv
    · exact cur.trans (congrArg some (toNat_ofNat_lt (by omega)).symm)
    obtain ⟨a,ha,rfl⟩ := look_mem hv
    obtain ⟨small,nc,nt⟩ := shared_regs a ha
    exact (keep _ small nc nt).trans (hs.2.2 _ _ hv)
  refine ⟨Shuffle.ready_abs (a := u (d.flags f w b (lane t))) hw hz
    rfl rfl rfl rfl (toNat_ofNat_lt bit),?_⟩
  have post := Shuffle.Site.cast_abs (v := Shuffle.accept) (d.flags f w b) w hz
  rw [flags_winner,Nat.mod_eq_of_lt (show b.toNat < 2^32 by cases b <;> decide)] at post
  exact post.sub (Live.sub (by live))

private theorem land (hw : w < 8) (ht : coeff t = k) (hn : n ≤ Read.stop p)
    (hs : Abs s 2605 (d.pending f w n t)) (sent : d.flags f w b (lane t) = d.own f (lane t)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k w n b t z := by
  have bit : (decide (d.codes f (lane t) = 1)).toNat = d.own f (lane t) := by
    unfold own
    by_cases h : d.codes f (lane t) = 1 <;> simp [h]
  have flag : s.regs 455 = some (decide (d.codes f (lane t) = 1)).toNat := by
    rw [bit]
    exact (hs.2.2 455 (u (d.own f (lane t))) rfl).trans
      (congrArg some (toNat_ofNat_lt ((d.own_le _ _).trans_lt (by decide))))
  obtain ⟨z,l,hz⟩ := Exact.merge (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (Entry.code t) hs.1 hs.2.1 flag
  have bound : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  refine ⟨z,l.path,finish (s := s) (pc := 2605) hw ht hn (hs.sub (Live.sub (by live)))
    hz.safe hz.line ?_ ?_ (fun i hi _ _ => hz.keep i (show i ≠ 2341 from (Nat.lt_trans hi (by decide)).ne))⟩
  · rw [sent,← bit]
    exact hz.operand
  exact (hz.keep 142 (by decide)).trans ((hs.2.2 142 (u n) rfl).trans
    (congrArg some (toNat_ofNat_lt (by omega))))

theorem quick (d : Draw p) (hn : d.next c w ≤ Read.stop p) (hw : w < 8)
    (ht : coeff t = k) (hs : d.Sent f c w t s)
    (yes : Trial.verdict d.param (f w) = some true) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k w (d.next c w) true t z := by
  have code := codes_accept (d := d) yes
  obtain ⟨y,l,hy⟩ := route (R := R) (M := M) (N := N) hw hn hs (.inl code)
  rw [ite_eq_left code] at hy
  obtain ⟨z,m,hz⟩ := land (R := R) (M := M) (N := N) hw ht hn hy (flags_accept code _)
  exact ⟨z,l.before m,hz⟩

theorem lose (d : Draw p) (b : Bool) (hw : w < 8) (ht : coeff t = k)
    (hs : d.Sent f c w t s) (tie : Trial.verdict d.param (f w) = none)
    (room : d.next c w+3 ≤ Read.stop p) (ne : w ≠ lane t) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k w (d.next c w+3) b t z := by
  have code := codes_tie (d := d) tie
  obtain ⟨y,l,hy⟩ := route (R := R) (M := M) (N := N) hw (by omega) hs (.inr code)
  rw [ite_eq_right (show d.codes f w ≠ 1 by omega),ite_eq_left room,ite_eq_right ne] at hy
  obtain ⟨z,m,hz⟩ := land (R := R) (M := M) (N := N) hw ht room hy (flags_other (b := b) ne)
  exact ⟨z,l.before m,hz⟩

theorem short (d : Draw p) (hn : d.next c w ≤ Read.stop p) (hw : w < 8)
    (hs : d.Sent f c w t s) (tie : Trial.verdict d.param (f w) = none)
    (no : Read.stop p < d.next c w+3) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.End none t z := by
  have code := codes_tie (d := d) tie
  obtain ⟨z,l,hz⟩ := route (R := R) (M := M) (N := N) hw hn hs (.inr code)
  rw [ite_eq_right (show d.codes f w ≠ 1 by omega),ite_eq_right (not_le.mpr no)] at hz
  exact ⟨z,l,hz⟩

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
