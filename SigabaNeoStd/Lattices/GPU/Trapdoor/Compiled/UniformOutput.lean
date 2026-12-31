import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformGrid

/-!
# The initialized key coefficients and exhaustion of either tape block
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem contribution_zero (g : ℕ → ℕ) (i : ℕ) :
    contribution g i = 0 ↔ ∀ j, i ≤ j → j < i+4 → g j = 0 := by
  unfold contribution
  constructor
  · intro h j lo hi
    have : j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  · intro h
    rw [h i le_rfl (by omega),h (i+1) (by omega) (by omega),
      h (i+2) (by omega) (by omega),h (i+3) (by omega) (by omega)]
    rfl

theorem missing_zero {q : ℕ} (v : Option (Fin q)) : missing v = 0 ↔ v.isSome := by
  cases v <;> simp [missing]

theorem exhausted (f : Tape) :
    limit w f = 0 ↔ (∀ j < 139264, (left f j).isSome) ∧
      (∀ j < shortCount w, (secret f j).isSome) := by
  have he : limit w f = 0 ↔ ∀ t : Id w, damage f (first t) = 0 := by
    unfold limit
    split <;> simp_all
  rw [he]
  constructor
  · intro all
    constructor
    · intro j hj
      obtain ⟨t,lo,hi⟩ := covers (w := w) (i := j) (by omega)
      have ok := all t
      rw [damage,ite_eq_left (by omega : first t < 139264),contribution_zero] at ok
      exact (missing_zero _).mp (ok _ lo hi)
    · intro j hj
      obtain ⟨t,lo,hi⟩ := covers (w := w) (i := 139264+j) (by omega)
      have ok := all t
      have ha : first t%4 = 0 := Nat.mul_mod_left _ _
      rw [damage,ite_eq_right (by omega : ¬first t < 139264),contribution_zero] at ok
      exact (missing_zero _).mp (ok j (by omega) (by omega))
  · rintro ⟨pub,sec⟩ t
    have ha : first t%4 = 0 := Nat.mul_mod_left _ _
    have hl := first_lt t
    unfold damage
    split <;> rw [contribution_zero] <;> intro j lo hi
    · exact (missing_zero _).mpr (pub _ (by omega))
    · exact (missing_zero _).mpr (sec _ (by omega))

def fills (w : ℕ) (key : Buffer) (f : Tape) (m : Mem) :=
  key.initialized m 4 (flagIndex w) (limit w f) ∧
  (∀ j < 139264, key.initialized m 4 (16400+j) (result (left f j)).val) ∧
  ∀ j < shortCount w, let v := result (secret f j)
    key.initialized m 4 (secretLo w+j) (short 2013265921 v) ∧
    key.initialized m 4 (secretHi w+j) (short 1811939329 v)

theorem read {m : Mem} (h : ∀ t l, writes (w := w) key t l → m l = key.image 4 (values w f) l)
    (t : Id w) (ha : assigned w (first t) i) (hv : values w f i < 2^32) :
    key.initialized m 4 i (values w f i) := by
  exact Buffer.readImage hv fun l a => h t l ((hit (w := w) a).mpr ha)

theorem filled {m : Mem} (st : (status w key).Has m (limit w f))
    (h : ∀ t l, writes (w := w) key t l → m l = key.image 4 (values w f) l) : fills w key f m := by
  have := offsets w
  refine ⟨(Buffer.maximum_has _ _).mp st,?_,?_⟩
  · intro j hj
    obtain ⟨t,ht⟩ := covers (w := w) (i := j) (by omega)
    have val : values w f (16400+j) = (result (left f j)).val := by
      rw [values,ite_eq_left (by omega : 16400+j < secretLo w),Nat.add_sub_cancel_left]
    rw [← val]
    exact read h t ((extent t ht).1 hj) (by rw [val]; have := (result (left f j)).isLt;omega)
  · intro j hj
    obtain ⟨t,ht⟩ := covers (w := w) (i := 139264+j) (by omega)
    obtain ⟨lo,hi⟩ := (extent t ht).2 (by omega)
    rw [show (16400+1024*w)+(139264+j) = secretLo w+j by omega] at lo
    rw [show (16400+140288*w)+(139264+j) = secretHi w+j by omega] at hi
    have low : values w f (secretLo w+j) = short 2013265921 (result (secret f j)) := by
      rw [values,ite_eq_right (by omega : ¬secretLo w+j < secretLo w),
        ite_eq_left (by omega : secretLo w+j < secretHi w),Nat.add_sub_cancel_left]
    have high : values w f (secretHi w+j) = short 1811939329 (result (secret f j)) := by
      rw [values,ite_eq_right (by omega : ¬secretHi w+j < secretLo w),
        ite_eq_right (by omega : ¬secretHi w+j < secretHi w),Nat.add_sub_cancel_left]
    dsimp only
    rw [← low,← high]
    exact ⟨read h t lo (by rw [low];unfold short Recovery.residue Recovery.u32;split <;> omega),
      read h t hi (by rw [high];unfold short Recovery.residue Recovery.u32;split <;> omega)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
