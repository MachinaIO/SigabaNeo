import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadSites

/-!
# The tape words of a lane of `gadget_kernel`

The coin tape holds 896 attempts for each of the 1024 coefficients, one
64-bit word each. Lane `l` of coefficient `c` reads word `(k+l)*1024+c` in
the round whose counter in register 193 is `k`, as long as `k+l < 896`.
Beyond the tape it reads nothing and continues with the word zero.

The launch is the decoded one of `Entry.launch`: blocks of 64 threads and any
number of blocks. A lane is identified only by its coefficient
`Entry.coeff` and its offset `Entry.lane` among the eight lanes of the
coefficient.

## How to use

* `Tape p f` states that the coin allocation holds the words `f`.
* `context t` lists the registers of `Entry.entered t` that the rounds read.
  `entered_context` supplies them at the entry.
* `prepare` runs instructions 217 to 224 and establishes `round t 0`.
* `round t k` lists what both reads of round `k` need: the counter `k` in
  register 193, the lane offset in register 187, zero in register 166, the
  coefficient in register 17 and the tape pointer in register 16. No
  instruction between the two reads has to keep anything else. `round_kept`
  carries the list over a step that keeps the registers below 194, and
  `round_next` installs a new counter.
* `first` runs instructions 225 to 235 and `second` runs instructions 2679 to
  2690 of round `k`. Register 197, respectively 2403, then holds
  `value f t k`, and every register that the site does not write keeps its
  listed value. `firstHit`, `firstMiss`, `secondHit` and `secondMiss` give the
  full register lists of the two cases.
* The read set only has to cover the bytes of `word t k`, and only when the
  attempt is on the tape. `word_inj` separates the words of different lanes.

Every step has an empty write set, so memory is unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params launch machine Id coeff lane Active rows degree)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {f : ℕ → ℕ} {R : WriteSet} {N : Mem} {s : Thread} {ρ σ : SymRegs}
  {k : ℕ} {t : Id p}

/-- Number of 64-bit words on the tape. -/
def tapeWords := attempts*degree

/-- A launch whose coin allocation holds the words `f`. -/
structure Tape (p : Params) (f : ℕ → ℕ) : Prop where
  admit : (launch p).Admits gadget_kernel
  source : p.coins.Fits p.heap (8*tapeWords)
  words : ∀ i < tapeWords, p.coins.initialized (machine p).init 8 i (f i)

/-- Index of the tape word of the lane in the round with counter `k`. -/
def word (t : Id p) (k : ℕ) := index (coeff t) k (lane t)

/-- The word that the lane obtains in the round with counter `k`. -/
def value (f : ℕ → ℕ) (t : Id p) (k : ℕ) := if Valid k (lane t) then f (word t k) else 0

theorem word_lt (a : Active t) (hv : Valid k (lane t)) : word t k < tapeWords :=
  index_lt hv a

theorem value_eq (hv : Valid k (lane t)) : value f t k = f (word t k) := ite_eq_left hv

theorem value_zero (hv : ¬Valid k (lane t)) : value f t k = 0 := ite_eq_right hv

/-- Equal tape words belong to the same coefficient and the same attempt. -/
theorem word_inj {x y : Id p} {j : ℕ} (ax : Active x) (ay : Active y)
    (h : word x k = word y j) : coeff x = coeff y ∧ k+lane x = j+lane y :=
  index_inj ax ay h

/-- In one round different lanes read different tape words. -/
theorem word_unique {x y : Id p} (ax : Active x) (ay : Active y) (h : word x k = word y k) :
    x = y := by
  obtain ⟨hc,hl⟩ := word_inj ax ay h
  exact Entry.coeff_unique hc (by omega)

/-- The physical load of the tape word of the lane. -/
theorem readWord (h : Tape p f) (a : Active t) (hv : Valid k (lane t))
    (hr : ∀ l, p.coins.field 8 (word t k) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 8
      (addPtr p.coins.addr (8*word t k)).toNat (u (f (word t k))).toNat := by
  have lt := word_lt a hv
  have held := h.words _ lt
  rw [toNat_ofNat_lt (lt_of_lt_of_eq held.1 (by norm_num))]
  exact Buffer.load h.source h.admit Entry.globals (.inr rfl) (by omega) t hr held

/-! ## Registers of the rounds -/

/-- Registers of an entered lane that the setup and the rounds read. -/
def context (t : Id p) : SymRegs :=
  [(11,u t.2.val),(21,u (rows+coeff t)),(7,u p.out.addr),(17,u (coeff t)),(16,u p.coins.addr)]

theorem entered_context (t : Id p) : Live (Entry.entered t) (context t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Registers that both reads of the round with counter `k` need. -/
def round (t : Id p) (k : ℕ) : SymRegs := operands p.coins.addr (coeff t) k (lane t) 0

/-- A step that keeps the registers below 194 keeps the round. -/
theorem round_kept (live : Live ρ (round t k)) (same : ∀ r, r < 194 → look σ r = look ρ r) :
    Live σ (round t k) :=
  ⟨(same _ (by decide)).trans live.1,(same _ (by decide)).trans live.2.1,
    (same _ (by decide)).trans live.2.2.1,(same _ (by decide)).trans live.2.2.2.1,
    (same _ (by decide)).trans live.2.2.2.2.1,trivial⟩

/-- A new counter in register 193 starts the next round when the other four
registers are kept. -/
theorem round_next {j : ℕ} (live : Live ρ (round t k)) (count : look σ 193 = some (u j))
    (same : ∀ r, r = 187 ∨ r = 166 ∨ r = 17 ∨ r = 16 → look σ r = look ρ r) :
    Live σ (round t j) :=
  ⟨count,(same _ (.inl rfl)).trans live.2.1,(same _ (.inr (.inl rfl))).trans live.2.2.1,
    (same _ (.inr (.inr (.inl rfl)))).trans live.2.2.2.1,
    (same _ (.inr (.inr (.inr rfl)))).trans live.2.2.2.2.1,trivial⟩

private theorem round_operands' (live : Live ρ (round t k)) :
    Live ρ (operands' p.coins.addr (coeff t) k (lane t)) :=
  ⟨live.1,live.2.1,live.2.2.2.1,live.2.2.2.2.1,trivial⟩

/-- Instructions 217 to 224 on an entered lane whose register 166 is zero.
The lane arrives at the first read of round zero. -/
theorem prepare (h : Abs s 217 ρ) (live : Live ρ (context t)) (zero : look ρ 166 = some 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 225 (prepared p.out.addr (rows+coeff t) t.2.val ++ ρ) ∧
      Live (prepared p.out.addr (rows+coeff t) t.2.val ++ ρ) (round t 0) := by
  have hl : t.2.val < 64 := t.2.isLt
  obtain ⟨z,run,hz⟩ := setup (R := R) (M := (machine p).init) (N := N) (Entry.code t)
    (Entry.window t) (tid := t.2.val) (by omega) h ⟨live.1,live.2.1,live.2.2.1,trivial⟩
  refine ⟨z,run,hz,rfl,?_,(prepared_keep (by decide)).trans zero,
    (prepared_keep (by decide)).trans live.2.2.2.1,
    (prepared_keep (by decide)).trans live.2.2.2.2.1,trivial⟩
  rw [Entry.lane_eq]
  rfl

/-! ## The first read: instructions 225 to 235 -/

/-- An attempt on the tape: register 197 holds the tape word. -/
theorem firstHit (h : Tape p f) (a : Active t) (hv : Valid k (lane t)) (hs : Abs s 225 ρ)
    (live : Live ρ (round t k)) (hr : ∀ l, p.coins.field 8 (word t k) l → R l) :
    ∃ y, Lane (machine p) t R (machine p).init N s y blank ∧
      Abs y 236 (fetched p.coins.addr (coeff t) k (lane t) (u (f (word t k))) ++ ρ) :=
  hit (Entry.code t) (Entry.window t) hv hs live (readWord h a hv hr)

/-- An attempt beyond the tape: register 197 holds zero and no memory is read. -/
theorem firstMiss (hk : k+8 < 2^32) (hv : ¬Valid k (lane t)) (hs : Abs s 225 ρ)
    (live : Live ρ (round t k)) :
    ∃ y, Lane (machine p) t R (machine p).init N s y blank ∧
      Abs y 236 (gate k (lane t) 0 1 ++ ρ) := by
  have hl := Entry.lane_lt t
  exact miss (Entry.code t) (Entry.window t) (by omega) hv hs live

/-- Instructions 225 to 235 of the round with counter `k`. -/
theorem first (h : Tape p f) (a : Active t) (hk : k+8 < 2^32) (hs : Abs s 225 ρ)
    (live : Live ρ (round t k))
    (hr : Valid k (lane t) → ∀ l, p.coins.field 8 (word t k) l → R l) :
    ∃ y σ, Lane (machine p) t R (machine p).init N s y blank ∧ Abs y 236 σ ∧
      look σ 197 = some (u (value f t k)) ∧ ∀ r, r < 194 ∨ 202 < r → look σ r = look ρ r := by
  have hl := Entry.lane_lt t
  obtain ⟨y,σ,run,hy,val,keep⟩ := read (R := R) (M := (machine p).init) (N := N)
    (v := u (f (word t k))) (Entry.code t) (Entry.window t) (by omega) hs live
    (fun hv => readWord h a hv (hr hv))
  refine ⟨y,σ,run,hy,?_,keep⟩
  by_cases hv : Valid k (lane t)
  · rw [val,value_eq hv,ite_eq_left hv]
  · rw [val,value_zero hv,ite_eq_right hv]
    rfl

/-! ## The second read: instructions 2679 to 2690 -/

/-- An attempt on the tape: register 2403 holds the tape word. -/
theorem secondHit (h : Tape p f) (a : Active t) (hv : Valid k (lane t)) (hs : Abs s 2679 ρ)
    (live : Live ρ (round t k)) (hr : ∀ l, p.coins.field 8 (word t k) l → R l) :
    ∃ y, Lane (machine p) t R (machine p).init N s y blank ∧
      Abs y 2691 (fetched' p.coins.addr (coeff t) k (lane t) (u (f (word t k))) ++ ρ) :=
  hit' (Entry.code t) (Entry.window t) hv hs (round_operands' live) (readWord h a hv hr)

/-- An attempt beyond the tape: register 2403 holds zero and no memory is read. -/
theorem secondMiss (hk : k+8 < 2^32) (hv : ¬Valid k (lane t)) (hs : Abs s 2679 ρ)
    (live : Live ρ (round t k)) :
    ∃ y, Lane (machine p) t R (machine p).init N s y blank ∧
      Abs y 2691 (gate' k (lane t) 1 ++ ρ) := by
  have hl := Entry.lane_lt t
  exact miss' (Entry.code t) (Entry.window t) (by omega) hv hs (round_operands' live)

/-- Instructions 2679 to 2690 of the round with counter `k`. The lane obtains
the same word as at the first read of the round. -/
theorem second (h : Tape p f) (a : Active t) (hk : k+8 < 2^32) (hs : Abs s 2679 ρ)
    (live : Live ρ (round t k))
    (hr : Valid k (lane t) → ∀ l, p.coins.field 8 (word t k) l → R l) :
    ∃ y σ, Lane (machine p) t R (machine p).init N s y blank ∧ Abs y 2691 σ ∧
      look σ 2403 = some (u (value f t k)) ∧ look σ 2402 = some 0 ∧
      ∀ r, r < 2399 ∨ 2408 < r → look σ r = look ρ r := by
  have hl := Entry.lane_lt t
  obtain ⟨y,σ,run,hy,val,zero,keep⟩ := read' (R := R) (M := (machine p).init) (N := N)
    (v := u (f (word t k))) (Entry.code t) (Entry.window t) (by omega) hs
    (round_operands' live) (fun hv => readWord h a hv (hr hv))
  refine ⟨y,σ,run,hy,?_,zero,keep⟩
  by_cases hv : Valid k (lane t)
  · rw [val,value_eq hv,ite_eq_left hv]
  · rw [val,value_zero hv,ite_eq_right hv]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
