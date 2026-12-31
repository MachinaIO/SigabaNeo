import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidate

/-!
# The tape words of an entered lane of `white_kernel`

The supplied tape holds `row sh` words for each of the `(136+w)*8` warps.
In round `r` lane `l` of warp `k` loads exactly word `k*row sh+r*pace sh+l`,
first in round zero straight after the entry. A shift above zero also loads
the word 32 places later, which is the same lane of the second row.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {f : ℕ → ℕ} {R : WriteSet} {N : Mem}

/-- Number of 64-bit words on the tape. -/
def tapeWords (p : Params) := p.warps*row p.shift

/-- A launch whose tape allocation holds the words `f`. -/
structure Input (p : Params) (f : ℕ → ℕ) : Prop where
  admit : (launch p).Admits (kernel p.base p.width)
  bounded : Bounded p
  source : p.coins.Fits p.heap (8*tapeWords p)
  words : ∀ i < tapeWords p, p.coins.initialized (machine p).init 8 i (f i)

theorem row_lt {t : Id p} (a : Active t) : (warp t+1)*row p.shift ≤ tapeWords p :=
  Nat.mul_le_mul_right _ a

theorem word_lt {t : Id p} {k : ℕ} (a : Active t)
    (hk : k*pace p.shift+lane t < reserve p.shift) : word t k < tapeWords p := by
  have := row_lt a
  unfold word
  rcases shape_cases p.shift with ⟨-,e₁,e₂,e₃,-⟩ | ⟨-,e₁,e₂,e₃,-⟩ <;> rw [e₁,e₂] at hk <;>
    rw [e₃] at this <;> rw [e₁,e₃] <;> omega

/-- The second word of a two-word candidate is on the tape. -/
theorem second_lt {t : Id p} {k : ℕ} (a : Active t)
    (hk : k*pace p.shift+lane t < reserve p.shift) (two : p.shift ≠ 0) :
    second t k < tapeWords p := by
  have top := row_lt a
  have small := lane_lt t
  unfold second word
  rcases shape_cases p.shift with ⟨e,-⟩ | ⟨-,e₁,e₂,e₃,-⟩
  · exact (two e).elim
  · rw [e₁,e₂] at hk
    rw [e₃] at top
    rw [e₁,e₃]
    omega

theorem word_eq (t : Id p) (k : ℕ) :
    warp t*row p.shift+lane t+k*pace p.shift = word t k := by
  unfold word
  omega

/-- The physical load of the first word of round `k`. -/
theorem readWord (h : Input p f) {t : Id p} {k : ℕ} (a : Active t)
    (hk : k*pace p.shift+lane t < reserve p.shift)
    (hr : ∀ l, p.coins.field 8 (word t k) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 8
      (addPtr p.coins.addr (8*word t k)).toNat (u (f (word t k))).toNat := by
  have lt := word_lt a hk
  have hv := h.words _ lt
  rw [toNat_ofNat_lt (lt_of_lt_of_eq hv.1 (by norm_num))]
  exact Buffer.load h.source h.admit rfl (.inr rfl) (by omega) t hr hv

/-- The physical load of the second word of round `k`, at the address of the
first word plus 256 bytes. -/
theorem readSecond (h : Input p f) {t : Id p} {k : ℕ} (a : Active t)
    (hk : k*pace p.shift+lane t < reserve p.shift) (two : p.shift ≠ 0)
    (hr : ∀ l, p.coins.field 8 (second t k) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) (Candidate.loadWidth p.shift)
      (Lachesis.ofInt 64 (((addPtr p.coins.addr (8*word t k)).toNat : ℤ)+256))
      (Candidate.loaded p.shift (f (second t k))) := by
  have lt := second_lt a hk two
  have hv := h.words _ lt
  have load := Buffer.load h.source h.admit rfl (.inr rfl) (by omega) t hr hv
  have lim := h.source.top h.admit
  have here : second t k = word t k+32 := rfl
  rw [Native.add_val (by omega)] at load
  rw [Candidate.loadWidth,ite_eq_right h.bounded.plain,Candidate.loaded,
    ite_eq_right h.bounded.plain,
    Native.add_val (by omega)]
  have e : Lachesis.ofInt 64 (((p.coins.addr+8*word t k : ℕ) : ℤ)+256) =
      p.coins.addr+8*second t k := by
    unfold Lachesis.ofInt
    omega
  rw [e]
  exact load

theorem round_lt {t : Id p} {k : ℕ} (hk : k*pace p.shift+lane t < reserve p.shift) :
    k < 2^26 := by
  rcases shape_cases p.shift with ⟨-,e₁,e₂,-⟩ | ⟨-,e₁,e₂,-⟩ <;> rw [e₁,e₂] at hk <;> omega

/-- Instructions 25 to 30 of round `k` on an entered lane, from any state that
holds the round, the lane offset and the tape pointer. -/
theorem fetch (h : Input p f) {t : Id p} {k : ℕ} {s : Thread} {ρ : SymRegs} (a : Active t)
    (hk : k*pace p.shift+lane t < reserve p.shift)
    (hr : ∀ l, p.coins.field 8 (word t k) l → R l)
    (hs : Abs s 25 ρ)
    (live : Live ρ (operands p.coins.addr (warp t*row p.shift+lane t) k)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 31 (fetched p.coins.addr (warp t*row p.shift+lane t) k (pace p.shift)
        (u (f (word t k))) ++ ρ) := by
  have ld := readWord h a hk hr
  rw [← word_eq] at ld ⊢
  have shape : (turn p.shift = 5 ∧ pace p.shift = 32) ∨ (turn p.shift = 6 ∧ pace p.shift = 64) := by
    rcases shape_cases p.shift with ⟨-,e₁,-,-,e₂⟩ | ⟨-,e₁,-,-,e₂⟩
    · exact .inl ⟨e₂,e₁⟩
    · exact .inr ⟨e₂,e₁⟩
  exact round (listed h.bounded.plain t) shape (window t) (round_lt hk) hs live ld

/-- Instructions 0 to 30: an entered lane holds its first tape word. -/
theorem first (h : Input p f) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : Active t)
    (hr : ∀ l, p.coins.field 8 (word t 0) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 31 (fetched p.coins.addr (warp t*row p.shift+lane t) 0 (pace p.shift)
        (u (f (word t 0))) ++ entered t) := by
  have hl := lane_lt t
  have room : 0*pace p.shift+lane t < reserve p.shift := by
    rcases shape_cases p.shift with ⟨-,-,e,-⟩ | ⟨-,-,e,-⟩ <;> rw [e] <;> omega
  obtain ⟨b,boot,hb⟩ := enter (R := R) (N := N) h.bounded ro a
  obtain ⟨z,load,hz⟩ := fetch (R := R) (N := N) h a (k := 0) room hr hb
    ⟨rfl,rfl,rfl,trivial⟩
  exact ⟨z,boot.before load,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
