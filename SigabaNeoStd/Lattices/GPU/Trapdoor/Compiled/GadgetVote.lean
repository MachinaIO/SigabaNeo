import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPitch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallotSites

/-!
# The vote of a proposal of `gadget_kernel` and the selection of its winner

`GadgetPitch` brings a lane to the vote of instruction 396 or 2854 with the registers
`Pitch.first` or `Pitch.second` of its tape word. This file hands those registers to the
ballot and to the winner selection of `GadgetBallotSites`.

* `votes q f l` is the vote of the lane whose tape word is `f l`: the verdict of the screen
  is not a rejection.
* `value q f l` is the candidate of that lane as a register word.
* `ready₁` and `ready₂` give the raw facts of the ballot from the registers of the proposal.
* `select₁` and `select₂` run the ballot and the ten instructions after it. A group without
  a vote returns to the context of the round at instruction 2489 or 4955. Otherwise the
  lane reaches the shuffle of instruction 407 or 2865 with the results of the selection in
  front of the registers of its proposal.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Vote
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params machine Id coeff lane)
open White.Entry (look_skip)
open White.Offer (look_cons)
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread}
  {i k c : ℕ} {x : ℤ} {v : ZMod 2013265921} {f : ℕ → Word64} {r : Word64}

/-- The vote of the lane with tape word `f l`: its verdict is not a rejection. -/
noncomputable def votes (q : Trial.Params) (f : ℕ → Word64) (l : ℕ) : Bool :=
  decide (Sum.DecisionFirst.FP.code (Trial.verdict q (f l)) ≠ 0)

/-- The candidate of the lane with tape word `f l` as a register word. -/
def value (q : Trial.Params) (f : ℕ → Word64) (l : ℕ) : UInt64 :=
  u (ofInt 64 (Trial.value q (f l)))

/-- The predicate register of a proposal holds the vote. -/
private theorem flag (q : Trial.Params) (f : ℕ → Word64) (l : ℕ) :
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

/-! ## The vote of instruction 396 -/

private theorem first_regs : ∀ e ∈ Pitch.first t v c r, e.1 < 345 := by
  intro e he
  simp only [Pitch.first,Tie.offerA,List.mem_cons,List.mem_append,List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | (rfl | rfl | rfl | rfl | rfl) | he
  iterate 7 (dsimp only; omega)
  exact (Context.lift_regs e he).1.trans (by decide)

private theorem first_keep {n : ℕ} (hn : n < 194) :
    look (Pitch.first t v c r) n = look (Context.lift t v c) n := by
  simp only [Pitch.first,Tie.offerA,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega)]

/-- The raw facts of the first ballot from the registers of a lift proposal. -/
theorem ready₁ (htk : coeff t = k) (h : Abs s 396 (Pitch.first t v c (f (lane t)))) :
    Ballot.first.Ready (votes (Trial.lift v) f) (Ballot.octet k) (lane t) s := by
  subst htk
  exact Ballot.first_ready_abs h rfl (flag _ f _) rfl

/-- The first ballot followed by instructions 397 to 406. Without a vote in the group the
lane returns to the context of the round. Otherwise it holds the results of the selection
of the first voting lane together with the registers of its proposal. -/
theorem select₁ (htk : coeff t = k) (hc : c+8 < 2^32)
    (h : Abs s 396 (Pitch.first t v c (f (lane t)))) :
    let q := Trial.lift v
    let w := Lanes.first (Lanes.ballot (votes q f) 8) 8
    ∃ y, Lane (machine p) t R M N (Ballot.first.cast (votes q f) (Ballot.octet k) s) y blank ∧
      if w = 8 then Abs y 2489 (Context.lift t v c)
      else Abs y 407 (Winner.first.results w c (value q f (lane t)) ++
        Pitch.first t v c (f (lane t))) := by
  intro q w
  subst htk
  obtain ⟨y,σ,run,abs,live,keep⟩ := Ballot.first_select (R := R) (M := M) (N := N)
    (t := t) (f := votes q f) hc h rfl rfl rfl (a := value q f (lane t)) rfl
  have old : ∀ n a, look (Pitch.first t v c (f (lane t))) n = some a → look σ n = some a :=
    fun n a ha => by
      obtain ⟨e,he,rfl⟩ := look_mem ha
      exact (keep e.1 (.inl (first_regs e he))).trans ha
  have abs : Abs y (if w = 8 then 2489 else 407) σ := abs
  have live : w < 8 → Live σ (Winner.first.results w c (value q f (lane t))) := live
  have le : w ≤ 8 := (Lanes.first_spec _ 8).1
  refine ⟨y,run,?_⟩
  clear_value w
  by_cases hw : w = 8
  · simp only [hw,↓reduceIte] at abs ⊢
    exact abs.sub fun n a ha => by
      obtain ⟨e,he,rfl⟩ := look_mem ha
      exact old _ _ ((first_keep (Context.lift_regs e he).1).trans ha)
  · simp only [hw,↓reduceIte] at abs ⊢
    have lt : w < 8 := lt_of_le_of_ne le hw
    exact abs.sub (joined old (live lt))

/-! ## The vote of instruction 2854 -/

private theorem second_regs : ∀ e ∈ Pitch.second t i x c r, e.1 < 2553 := by
  intro e he
  simp only [Pitch.second,Tie.offerB,List.mem_cons,List.mem_append,List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he
  iterate 9 (dsimp only; omega)
  exact (Context.digit_regs e he).1.trans (by decide)

private theorem second_keep {n : ℕ} (hn : n < 2399) (h40 : n ≠ 2256) (h60 : n ≠ 2260) :
    look (Pitch.second t i x c r) n = look (Context.digit t i x c) n := by
  simp only [Pitch.second,Tie.offerB,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega)]

/-- The raw facts of the second ballot from the registers of a digit proposal. -/
theorem ready₂ (htk : coeff t = k) (h : Abs s 2854 (Pitch.second t i x c (f (lane t)))) :
    Ballot.second.Ready (votes (Trial.digit i x) f) (Ballot.octet k) (lane t) s := by
  subst htk
  exact Ballot.second_ready_abs h rfl (flag _ f _) rfl

/-- The second ballot followed by instructions 2855 to 2864. Without a vote in the group
the lane returns to the context of the round. Otherwise it holds the results of the
selection of the first voting lane together with the registers of its proposal. -/
theorem select₂ (htk : coeff t = k) (hc : c+8 < 2^32)
    (h : Abs s 2854 (Pitch.second t i x c (f (lane t)))) :
    let q := Trial.digit i x
    let w := Lanes.first (Lanes.ballot (votes q f) 8) 8
    ∃ y, Lane (machine p) t R M N (Ballot.second.cast (votes q f) (Ballot.octet k) s) y blank ∧
      if w = 8 then Abs y 4955 (Context.digit t i x c)
      else Abs y 2865 (Winner.second.results w c (value q f (lane t)) ++
        Pitch.second t i x c (f (lane t))) := by
  intro q w
  subst htk
  obtain ⟨y,σ,run,abs,live,keep⟩ := Ballot.second_select (R := R) (M := M) (N := N)
    (t := t) (f := votes q f) hc h rfl rfl rfl (a := value q f (lane t)) rfl
  have old : ∀ n a, look (Pitch.second t i x c (f (lane t))) n = some a → look σ n = some a :=
    fun n a ha => by
      obtain ⟨e,he,rfl⟩ := look_mem ha
      exact (keep e.1 (.inl (second_regs e he))).trans ha
  have abs : Abs y (if w = 8 then 4955 else 2865) σ := abs
  have live : w < 8 → Live σ (Winner.second.results w c (value q f (lane t))) := live
  have le : w ≤ 8 := (Lanes.first_spec _ 8).1
  refine ⟨y,run,?_⟩
  clear_value w
  by_cases hw : w = 8
  · simp only [hw,↓reduceIte] at abs ⊢
    exact abs.sub fun n a ha => old n a (by
      obtain ⟨e,he,rfl⟩ := look_mem ha
      by_cases h56 : e.1 = 2256
      · rw [h56] at ha ⊢
        exact ha
      by_cases h60 : e.1 = 2260
      · rw [h60] at ha ⊢
        exact ha
      exact (second_keep (Context.digit_regs e he).1 h56 h60).trans ha)
  · simp only [hw,↓reduceIte] at abs ⊢
    have lt : w < 8 := lt_of_le_of_ne le hw
    exact abs.sub (joined old (live lt))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Vote
