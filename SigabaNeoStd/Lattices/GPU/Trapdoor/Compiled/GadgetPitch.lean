import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTiePack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOffer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetScreen

/-!
# One proposal of a lane of `gadget_kernel`, from the tape read to the vote

A lane makes a proposal in three steps without a store: it reads its tape word, forms the
candidate with its distance, and screens the candidate. This file composes the three steps
at both sites.

* `lift` runs instructions 225 to 395 from `Context.lift t v k` and arrives at the vote of
  instruction 396 with the registers `first t v k r`.
* `digit` runs instructions 2679 to 2853 from `Context.digit t i x k` and arrives at the
  vote of instruction 2854 with the registers `second t i x k r`.

In both statements `r` is the word `Column.words f (Entry.coeff t) (k+Entry.lane t)` of the
coefficient tape. A lane beyond the tape proposes with the word zero and reads no memory, so
the read set only has to cover the tape word of an attempt on the tape.

`first` and `second` list the predicate of the vote, the code of the verdict, the registers
`Tie.offerA` or `Tie.offerB` that the exact comparison reads, and the context of the round.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Pitch
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params machine Id coeff lane Active)
open White.Entry (look_skip)
open White.Offer (look_cons)
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {p : Params} {t : Id p} {R : WriteSet} {N : Mem} {f : Compiled.Tape} {s : Thread}
  {i k : ℕ} {x : ℤ} {v : ZMod 2013265921}

/-- The registers of a lift proposal at the vote of instruction 396. -/
noncomputable def first (t : Id p) (v : ZMod 2013265921) (k : ℕ) (r : Word64) : SymRegs :=
  let q := Trial.lift v
  (344,u (if Trial.verdict q r = some false then 0 else 1))::
    (208,u (Sum.DecisionFirst.FP.code (Trial.verdict q r)))::
    (Tie.offerA q r ++ Context.lift t v k)

/-- The registers of a digit proposal at the vote of instruction 2854. -/
noncomputable def second (t : Id p) (i : ℕ) (x : ℤ) (k : ℕ) (r : Word64) : SymRegs :=
  let q := Trial.digit i x
  (2552,u (if Trial.verdict q r = some false then 0 else 1))::
    (2414,u (Sum.DecisionFirst.FP.code (Trial.verdict q r)))::
    (Tie.offerB q r ++ Context.digit t i x k)

private theorem word_lt (y : ℤ) : ofInt 64 y < 2^64 := by
  unfold Lachesis.ofInt
  omega

private theorem attempts_lt (hk : k < Read.attempts) : k+8 < 2^32 := by
  unfold Read.attempts at hk
  omega

/-- The register of the tape word after a read holds the word of the coefficient tape. -/
private theorem tapeWord {y : Thread} {pc n : ℕ} {σ : SymRegs} (hy : Abs y pc σ)
    (val : look σ n = some (u (Read.value (fun j => (f j).val) t k))) :
    y.regs n = some (Column.words f (coeff t) (k+lane t)).val := by
  rw [Column.value] at val
  exact (hy.2.2 n _ val).trans (congrArg some (toNat_ofNat_lt (Fin.isLt _)))

/-- The lift offer hides no register of the context. -/
private theorem lifted_keep {q : Trial.Params} {r : Word64} {γ : SymRegs} {n : ℕ}
    (hn : n < 194) : look (Offer.lifted q r ++ γ) n = look γ n := by
  simp only [Offer.lifted,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega)]

/-- The digit offer hides no register of the context. -/
private theorem digitized_keep {q : Trial.Params} {r : Word64} {γ : SymRegs} {n : ℕ}
    (hn : n < 2399) : look (Offer.digitized q r ++ γ) n = look γ n := by
  simp only [Offer.digitized,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega)]

/-- Instructions 225 to 395 of round `k`: the lane reads its tape word, forms the candidate
of the lift and screens it. -/
theorem lift (h : Read.Tape p (fun j => (f j).val)) (a : Active t) (hk : k < Read.attempts)
    (hs : Abs s 225 (Context.lift t v k))
    (hr : Read.Valid k (lane t) → ∀ l, p.coins.field 8 (Read.word t k) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 396 (first t v k (Column.words f (coeff t) (k+lane t))) := by
  generalize hr' : Column.words f (coeff t) (k+lane t) = r
  have valid : Trial.Valid (Trial.lift v) := (Trial.lift_matches v).toValid
  obtain ⟨y,σ,read,hy,val,keep⟩ := Read.first (R := R) (N := N) h a (attempts_lt hk) hs
    Context.lift_round hr
  have word := tapeWord hy val
  rw [hr'] at word
  have hy' : Abs y 236 (Context.lift t v k) := hy.sub fun n c hc => by
    obtain ⟨e,he,rfl⟩ := look_mem hc
    exact (keep _ (.inl (Context.lift_regs e he).1)).trans hc
  obtain ⟨w,offer,hw⟩ := Offer.lift_offer (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) (Trial.lift v) valid r rfl rfl Context.lift_regs hy' word
    ((hy'.2.2 148 _ rfl).trans (congrArg some (toNat_ofNat_lt (word_lt _))))
    ((hy'.2.2 150 _ rfl).trans (congrArg some (toNat_ofNat_lt
      (valid.rem_lt.trans (valid.divisor.2.trans (by decide))))))
    (hy'.2.2 154 _ rfl)
  obtain ⟨z,τ,screen,hz,live,same⟩ := Screen.lift (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) (Entry.window t) (Trial.lift v) valid r hw
    (fun e he => by
      rcases List.mem_append.mp he with he | he
      · simp only [Offer.lifted,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      · exact (Context.lift_regs e he).1.trans (by decide))
    rfl rfl rfl rfl rfl rfl rfl
  refine ⟨z,read.before (offer.before screen),hz.sub fun n c hc => ?_⟩
  have hc : look ((344,u (if Trial.verdict (Trial.lift v) r = some false then 0 else 1))::
      (208,u (Sum.DecisionFirst.FP.code (Trial.verdict (Trial.lift v) r)))::
      (210,u (ofInt 64 (Trial.value (Trial.lift v) r)))::
      (209,u (White.Candidate.bucketOf r.val))::(211,u (White.Offer.lead r.val).val)::
      (242,u (Trial.distance (Trial.lift v) r % 2^64))::
      (243,u (Trial.distance (Trial.lift v) r / 2^64))::Context.lift t v k) n = some c := hc
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact live.1
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact live.2.1
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 210 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 209 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 211 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 242 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 243 (by decide) (by decide)).trans rfl
  obtain ⟨e,he,rfl⟩ := look_mem hc
  have lt := (Context.lift_regs e he).1
  exact (same e.1 (by omega) (by omega)).trans ((lifted_keep lt).trans hc)

/-- Instructions 2679 to 2853 of round `k`: the lane reads its tape word, forms the
candidate of digit `i` and screens it. -/
theorem digit (h : Read.Tape p (fun j => (f j).val)) (a : Active t) (hk : k < Read.attempts)
    (hi : i < 30) (hx : Column.Bounded (i+1) x) (hs : Abs s 2679 (Context.digit t i x k))
    (hr : Read.Valid k (lane t) → ∀ l, p.coins.field 8 (Read.word t k) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 2854 (second t i x k (Column.words f (coeff t) (k+lane t))) := by
  generalize hr' : Column.words f (coeff t) (k+lane t) = r
  have valid : Trial.Valid (Trial.digit i x) := (Trial.digit_matches i hi x hx).toValid
  obtain ⟨y,σ,read,hy,val,zero,keep⟩ := Read.second (R := R) (N := N) h a (attempts_lt hk) hs
    Context.digit_round hr
  have word := tapeWord hy val
  rw [hr'] at word
  have hy' : Abs y 2691 (Context.digit t i x k) := hy.sub fun n c hc => by
    obtain ⟨e,he,rfl⟩ := look_mem hc
    exact (keep _ (.inl (Context.digit_regs e he).1)).trans hc
  obtain ⟨w,offer,hw⟩ := Offer.digit_offer (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) (Trial.digit i x) valid r rfl Context.digit_regs hy' word
    (hy.2.2 2402 _ zero)
    ((hy'.2.2 2371 _ rfl).trans (congrArg some (toNat_ofNat_lt (word_lt _))))
    ((hy'.2.2 2373 _ rfl).trans (congrArg some (toNat_ofNat_lt
      (valid.rem_lt.trans (valid.divisor.2.trans (by decide))))))
    (hy'.2.2 2377 _ rfl)
    ((hy'.2.2 2256 _ rfl).trans (congrArg some (toNat_ofNat_lt
      (valid.divisor.2.trans (by decide)))))
  obtain ⟨z,τ,screen,hz,live,same⟩ := Screen.digit (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) (Entry.window t) (Trial.digit i x) valid r hw
    (fun e he => by
      rcases List.mem_append.mp he with he | he
      · simp only [Offer.digitized,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      · exact (Context.digit_regs e he).1.trans (by decide))
    rfl rfl rfl rfl rfl rfl rfl
  refine ⟨z,read.before (offer.before screen),hz.sub fun n c hc => ?_⟩
  have hc : look ((2552,u (if Trial.verdict (Trial.digit i x) r = some false then 0 else 1))::
      (2414,u (Sum.DecisionFirst.FP.code (Trial.verdict (Trial.digit i x) r)))::
      (2402,u (ofInt 64 (Trial.value (Trial.digit i x) r)))::
      (2415,u (White.Candidate.bucketOf r.val))::(2416,u (White.Offer.lead r.val).val)::
      (2450,u (Trial.distance (Trial.digit i x) r % 2^64))::
      (2451,u (Trial.distance (Trial.digit i x) r / 2^64))::
      (2256,u (Trial.digit i x).a)::(2260,u (Trial.digit i x).b)::
      Context.digit t i x k) n = some c := hc
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact live.1
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact live.2.1
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2402 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2415 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2416 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2450 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2451 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2256 (by decide) (by decide)).trans rfl
  rcases look_cons hc with ⟨rfl,rfl⟩ | hc
  · exact (same 2260 (by decide) (by decide)).trans rfl
  obtain ⟨e,he,rfl⟩ := look_mem hc
  have lt := (Context.digit_regs e he).1
  exact (same e.1 (by omega) (by omega)).trans ((digitized_keep lt).trans hc)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Pitch
