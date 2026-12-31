import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound

/-!
# The tape word of an entered lane of `white_kernel`

The supplied tape holds 840 words for each of the 1336 warps. In round `r`
lane `l` of warp `w` loads exactly word `w*840+r*32+l`, first in round zero
straight after the entry.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {f : ℕ → ℕ} {R : WriteSet} {N : Mem}

/-- Number of 64-bit words on the tape. -/
def tapeWords := 1336*840

/-- A launch whose tape allocation holds the words `f`. -/
structure Input (p : Params) (f : ℕ → ℕ) : Prop where
  admit : (launch p).Admits white_kernel
  bounded : Bounded p
  source : p.coins.Fits p.heap (8*tapeWords)
  words : ∀ i < tapeWords, p.coins.initialized (machine p).init 8 i (f i)

theorem word_lt {t : Id p} {k : ℕ} (a : Active t) (hk : k*32+lane t < 840) :
    word t k < tapeWords := by
  unfold Active at a
  unfold word tapeWords
  omega

theorem word_eq (t : Id p) (k : ℕ) : warp t*840+lane t+k*32 = word t k := by
  unfold word
  omega

/-- The physical load of word `warp*840+round*32+lane`. -/
theorem readWord (h : Input p f) {t : Id p} {k : ℕ} (a : Active t) (hk : k*32+lane t < 840)
    (hr : ∀ l, p.coins.field 8 (word t k) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 8
      (addPtr p.coins.addr (8*word t k)).toNat (u (f (word t k))).toNat := by
  have lt := word_lt a hk
  have hv := h.words _ lt
  rw [toNat_ofNat_lt (lt_of_lt_of_eq hv.1 (by norm_num))]
  exact Buffer.load h.source h.admit rfl (.inr rfl) (by unfold tapeWords at *; omega) t hr hv

/-- Instructions 25 to 30 of round `k` on an entered lane, from any state that
holds the round, the lane offset and the tape pointer. -/
theorem fetch (h : Input p f) {t : Id p} {k : ℕ} {s : Thread} {ρ : SymRegs} (a : Active t)
    (hk : k*32+lane t < 840) (hr : ∀ l, p.coins.field 8 (word t k) l → R l)
    (hs : Abs s 25 ρ) (live : Live ρ (operands p.coins.addr (warp t*840+lane t) k)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 31 (fetched p.coins.addr (warp t*840+lane t) k (u (f (word t k))) ++ ρ) := by
  have ld := readWord h a hk hr
  rw [← word_eq] at ld ⊢
  exact round (code t) (window t) (by omega) hs live ld

/-- Instructions 0 to 30: an entered lane holds its first tape word. -/
theorem first (h : Input p f) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : Active t)
    (hr : ∀ l, p.coins.field 8 (word t 0) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 31 (fetched p.coins.addr (warp t*840+lane t) 0 (u (f (word t 0))) ++ entered t) := by
  have hl := lane_lt t
  obtain ⟨b,boot,hb⟩ := enter (R := R) (N := N) h.bounded ro a
  obtain ⟨z,load,hz⟩ := fetch (R := R) (N := N) h a (k := 0) (by omega) hr hb
    ⟨rfl,rfl,rfl,trivial⟩
  exact ⟨z,boot.before load,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
