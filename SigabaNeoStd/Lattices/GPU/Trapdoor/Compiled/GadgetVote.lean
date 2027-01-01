import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPitch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerSites

/-!
# Selecting the first lane that passes the interval screen

The ballot masks off the other three coefficients of the warp. A
silent ballot preserves the cursor for the retry block. A winner
advances it by the number of complete prefixes through that lane.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Vote
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Entry (Params machine Id coeff lane)
open White.Entry (look_skip)
open White.Offer (look_cons)
open Sum.DecisionFirst.FP (look_mem)

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread}
  {k c : ℕ} {d : LoopState} {q : Trial.Params} {f : ℕ → Trial.Prefix} {r : Trial.Prefix}

/-- The vote of the lane with prefix `f l`: its verdict is not a rejection. -/
noncomputable def votes (q : Trial.Params) (f : ℕ → Trial.Prefix) (l : ℕ) : Bool :=
  decide (Sum.DecisionFirst.FP.code (Trial.verdict q (f l)) ≠ 0)

/-- The candidate of the lane with prefix `f l` as a register word. -/
def value (q : Trial.Params) (f : ℕ → Trial.Prefix) (l : ℕ) : UInt64 :=
  u (ofInt 64 (Trial.value q (f l)))

/-- The predicate register of a proposal holds the vote. -/
private theorem flag (q : Trial.Params) (f : ℕ → Trial.Prefix) (l : ℕ) :
    (u (if Trial.verdict q (f l) = some false then 0 else 1)).toNat = (votes q f l).toNat := by
  unfold votes
  rcases Trial.verdict q (f l) with _ | _ | _ <;> rfl

/-- Registers listed after the selection: its results, then everything that it kept. -/
private theorem joined {σ ρ : SymRegs}
    (keep : ∀ n a, look ρ n = some a → look σ n = some a) :
    ∀ {A : SymRegs}, Live σ A → ∀ n a, look (A ++ ρ) n = some a → look σ n = some a
  | [], _, n, a, h => keep n a h
  | (_,_) :: _, live, n, a, h => by
    rcases look_cons h with ⟨rfl,rfl⟩ | h
    · exact live.1
    · exact joined keep live.2 n a h

theorem below : ∀ e ∈ Screen.offered t d q c r, e.1 < 438 := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · dsimp only; decide
  rcases List.mem_cons.mp he with rfl|he
  · dsimp only; decide
  exact (Screen.below e he).2.trans_lt (by decide)

theorem ready (htk : coeff t = k) (h : Abs s 505 (Screen.offered t d q c (f (lane t)))) :
    Ballot.site.Ready (votes q f) (Ballot.octet k) (lane t) s := by
  subst htk
  exact Ballot.Site.Ready.ofAbs h rfl (flag q f _) rfl

theorem select (htk : coeff t = k) (hc : c+8*q.step < 2^32)
    (h : Abs s 505 (Screen.offered t d q c (f (lane t)))) :
    let w := Lanes.first (Lanes.ballot (votes q f) 8) 8
    ∃ y, Lane (machine p) t R M N (Ballot.site.cast (votes q f) (Ballot.octet k) s) y blank ∧
      if w = 8 then Abs y 2612 (Context.ballot t d q c)
      else Abs y 516 (Winner.site.results w (c+(w+1)*q.step) (value q f (lane t)) ++
        Screen.offered t d q c (f (lane t))) := by
  intro w
  subst htk
  obtain ⟨y,σ,run,abs,live,keep⟩ := Winner.select_word (R := R) (M := M) (N := N)
    (t := t) (x := value q f (lane t)) (Ballot.word (votes q f) (Ballot.position (coeff t)))
    (Winner.site_code p.base p.width) Winner.fresh (Entry.code t) (Entry.window t)
    (Ballot.position_le (coeff t)) hc
    (Ballot.Site.cast_abs (v := Ballot.site) h (votes q f) (Ballot.octet (coeff t))) (by live)
  rw [Ballot.winner_word] at abs live
  have old : ∀ n a, look (Screen.offered t d q c (f (lane t))) n = some a → look σ n = some a :=
    fun n a ha => by
      obtain ⟨e,he,rfl⟩ := look_mem ha
      have hlt := below e he
      exact (keep e.1 (.inl (Nat.lt_trans hlt (by decide)))).trans
        ((look_skip (show 438 ≠ e.1 by omega)).trans ha)
  have abs : Abs y (if w = 8 then 2612 else 516) σ := abs
  have live : w < 8 → Live σ
      (Winner.site.results w (c+(w+1)*q.step) (value q f (lane t))) := live
  have le : w ≤ 8 := (Lanes.first_spec _ 8).1
  refine ⟨y,run,?_⟩
  clear_value w
  by_cases hw : w = 8
  · simp only [hw,↓reduceIte] at abs ⊢
    exact (abs.sub old).sub (Live.sub (by live))
  · simp only [hw,↓reduceIte] at abs ⊢
    exact abs.sub (joined old (live (by omega)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Vote
