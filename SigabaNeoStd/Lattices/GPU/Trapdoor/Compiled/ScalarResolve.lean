import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarRatio
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffReturn
import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite

/-!
# The full exact scalar decision for a tied proposal
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Depot SigabaNeo.Lattices.Trapdoor.MP12 Profile
set_option exponentiation.threshold 1024

open Choice (FiniteLane Path)

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc}
  {u : Lanes lanes gx gy gz} {k : KDecoded} {R : Loc → Prop} {M N : Mem} {l : Loc}
  {j : Site} {s a b y z : Thread} {x : ℕ → ℕ}

def threshold (x : ℕ → ℕ) := Fixed.cutoff (ratio x) (x 1)
def randomWord (x : ℕ → ℕ) := Coin.value (x 2) (x 8) (x 9) (x 10)
def accept (x : ℕ → ℕ) : Bool := decide (randomWord x < threshold x)

structure Result (j : Site) (x : ℕ → ℕ) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = j.cmp.stop
  flag : z.regs j.cmp.flag = some (accept x).toNat
  kept : ∀ r < j.pack.low, j.pack.cc ≠ some r → z.regs r = s.regs r

theorem below (ly : Layout j) : j.cmp.coin.low = j.pack.low+92 := by
  rw [ly.coin,ly.base,Nat.add_assoc]

theorem Saved.returned (ly : Layout j) (ok : j.pack.Valid) (h : Saved j x s a)
    (out : j.cmp.call.Output a (ratio x) (x 1) b) : Saved j x s b := by
  have same : ∀ r, j.cmp.coin.low ≤ r → r < j.cmp.coin.low+393 → b.regs r = a.regs r := by
    intro r lo hi
    refine out.2.2.1 r (hi.trans_le ly.limit) ?_
    rw [ly.cc]
    intro e
    have := ok.cc r e
    have := below ly
    omega
  refine ⟨(same _ ?_ ?_).trans h.thr,(same _ ?_ ?_).trans h.coin,
    (same _ ?_ ?_).trans h.pre,(same _ ?_ ?_).trans h.a,(same _ ?_ ?_).trans h.b,
    (same _ ?_ ?_).trans h.d,?_⟩
  all_goals try solve
    | simp only [Coin.Site.thr,Coin.Site.coin,Coin.Site.pre,Coin.Site.a,Coin.Site.b,Coin.Site.d]
      omega
  intro r hr ne
  exact (out.2.2.1 r (hr.trans_le (by have lim := ly.limit; have eq := below ly; omega))
    (ly.cc.symm ▸ ne)).trans (h.kept r hr ne)

open Classical in
/-- Restrict the uniform array image to the private bytes of this lane. -/
noncomputable def after (f : Depot.Frame) (u : Lanes lanes gx gy gz)
    (x : ℕ → ℕ) (M : Mem) : Mem :=
  fun l => if Compare.wrote f u l then
    Compare.image f (fun _ _ => threshold x) (fun _ _ => randomWord x) M l
  else divided f u x M l

variable {f : Depot.Frame}

theorem after_cut : Holds f u cutWord 6 (threshold x) (after f u x M) :=
  (Compare.image_cut f u (fun _ _ => threshold x) (fun _ _ => randomWord x) M).same
    (fun _ h => ite_eq_left (.inl h))

theorem after_coin : Holds f u coinWord 6 (randomWord x) (after f u x M) :=
  (Compare.image_coin f u (fun _ _ => threshold x) (fun _ _ => randomWord x) M).same
    (fun _ h => ite_eq_left (.inr h))

theorem writes : (fun i => Numerator.written f u i ∨ Compare.wrote f u i) = whole f u := by
  funext i
  apply propext
  rw [Numerator.written_iff,Compare.wrote_iff]
  constructor
  · exact fun p => p.elim (·.whole (by decide)) (·.whole (by decide))
  · rintro ⟨n,hn,h⟩
    by_cases lt : n < 24
    · exact .inl ⟨n,lt,h⟩
    · right
      refine ⟨n-24,by unfold Depot.words at hn; omega,?_⟩
      rw [show cutWord + (n-24) = 0+n by unfold cutWord; omega]
      exact h

theorem after_other (no : ¬whole f u l) : after f u x M l = M l := by
  rw [← writes] at no
  exact (ite_eq_right (fun h => no (.inr h))).trans
    (divided_outside (fun h => no (.inl h)))

variable {H : Thread → Prop}

theorem finish (cd : Code j k) (hx : Bounds x) (read : ∀ l, whole j.f u l → R l)
    (h : Saved j x s a) (out : j.cmp.call.Output a (ratio x) (x 1) b)
    (rest : ∀ z, Result j x s z → Path ((shape lanes gx gy gz args heap).prog k) u R
      (after j.f u x M) (after j.f u x M) H z blank) :
    FiniteLane ((shape lanes gx gy gz args heap).prog k) u R (divided j.f u x M)
      (after j.f u x M) b H (Compare.wrote j.f u) := by
  have v := h.returned cd.layout cd.valid out
  obtain ⟨z,steps,safe,pc,flag,same⟩ := Compare.run (args := args) (heap := heap)
    (M := divided j.f u x M) (R := R) (t := u) (N := after j.f u x M) cd.cmp out
    v.thr v.coin v.pre v.a v.b v.d hx.pre (hx.coins 0 (by decide)) (hx.coins 1 (by decide))
    (hx.coins 2 (by decide)) after_cut after_coin
    (fun l e => read l ((Compare.wrote_iff.mp e).whole (by decide)))
  have post : Result j x s z := by
    refine ⟨safe,pc,?_,?_⟩
    · have eq : Compare.bit (randomWord x) (threshold x) = (accept x).toNat := by
        unfold Compare.bit accept
        by_cases hlt : randomWord x < threshold x <;> simp [hlt]
      rw [← eq]
      exact flag
    · intro r hr ne
      exact (same r (.inl (by have := below cd.layout; omega))).trans (v.kept r hr ne)
  have tail : FiniteLane ((shape lanes gx gy gz args heap).prog k) u R
      (after j.f u x M) (after j.f u x M) z H blank :=
    (rest z post).lane
  have seq := Choice.FiniteLane.seq steps tail
    (fun _ _ no => (ite_eq_right no).symm) (fun _ _ _ => rfl)
  simpa only [blank,or_false] using seq

/-- Arbitrary carries and branch choices give the same comparison bit.
The continuation may inspect the bit immediately before the next collective. -/
theorem run (cd : Code j k) (hx : Bounds x)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = k.body)
    (safe : s.fault = false) (pc : s.pc = j.pack.pc)
    (input : ∀ i < 11, s.val (((shape lanes gx gy gz args heap).prog k).env u)
      (j.pack.src i) = some (x i)) (read : ∀ l, whole j.f u l → R l)
    (rest : ∀ z, Result j x s z → Path ((shape lanes gx gy gz args heap).prog k) u R
      (after j.f u x M) (after j.f u x M) H z blank) :
    FiniteLane ((shape lanes gx gy gz args heap).prog k) u R M
      (after j.f u x M) s H (whole j.f u) := by
  have start : Path ((shape lanes gx gy gz args heap).prog k) u R M M
      (Arguments.Exit j.pack x s) s blank :=
    Arguments.run cd.valid cd.pack hc safe pc input
      (fun z e => Choice.Path.plain (Lane.nil z) e)
  apply start.continueFinite
  intro a ha
  obtain ⟨y,calcLane,call,savedRegs⟩ := divide (M := M) (args := args) (heap := heap)
    cd hx hc ha read
  have invoke : Path ((shape lanes gx gy gz args heap).prog k) u R
      (divided j.f u x M) (divided j.f u x M) (j.cmp.call.Output y (ratio x) (x 1)) y blank :=
    Cutoff.Call.run cd.call hc hx.bucket call
  have last := invoke.continueFinite (fun _ ret => finish cd hx read savedRegs ret rest)
  rw [← writes]
  exact Choice.FiniteLane.seq calcLane last (fun _ _ no => (divided_outside no).symm)
    (fun _ _ no => (ite_eq_right no).symm)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
