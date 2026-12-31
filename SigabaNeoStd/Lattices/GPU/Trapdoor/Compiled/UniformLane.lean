import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformBranches
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformWrites

/-!
# Four samples per thread with a shared exhaustion status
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

theorem allMain (h : Ready w P t key coins f) (hi : i+3 < 139264) (ha : i%4 = 0) :
    Runs w P t key f 11 (base key coins i) 252 (pubRegs key coins i)
      (four (leftField key) i) (contribution (fun j => missing (left f j)) i) :=
  ((mainEnter h hi ha).before (mainWrite0 h hi)).seq
    (((mainNext1 h hi).before (mainWrite1 h hi)).seq
      (((mainNext2 h hi).before (mainWrite2 h hi)).seq
        ((mainNext3 h hi).before (mainWrite3 h hi))))

theorem allSecret (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 11 (base key coins (139264+i)) 252 (secRegs w key coins i)
      (four (secretField w key) i) (contribution (fun j => missing (secret f j)) i) := by
  have bound : i+3 < 8355840 := by have := h.width; unfold shortCount at hi; omega
  exact ((secretEnter h bound).before (secretWrite0 h hi)).seq
    (((secretNext1 h bound).before (secretWrite1 h hi)).seq
      (((secretNext2 h bound).before (secretWrite2 h hi)).seq
        ((secretNext3 h bound).before (secretWrite3 h hi))))

theorem finish {s : Thread} {ρ : SymRegs} {W : WriteSet} {v : ℕ}
    (h : Ready w P t key coins f)
    (path : Path P t (status w key) key.outside P.init (key.image 4 (values w f))
      (fun z => Abs z 252 ρ) s W v) :
    Path P t (status w key) key.outside P.init (key.image 4 (values w f)) (halt P t) s W v := by
  have last (z : Thread) (hz : Abs z 252 ρ) : Path P t (status w key) key.outside P.init
      (key.image 4 (values w f)) (halt P t) z blank 0 := by
    have he : (P.env t).code[z.pc]? = some (none,.exit) := by rw [h.code,hz.2.1]; rfl
    exact .plain (Lane.exit hz.1 he) ⟨rfl,hz.1⟩
  simpa only [blank,or_false,Nat.max_zero] using path.bind last

theorem lane (h : Input w key coins heap f) (t : Id w) :
    let P := machine w key coins heap
    Path P t (status w key) key.outside P.init (key.image 4 (values w f)) (halt P t)
      (P.env t).start (payload w key (first t)) (damage f (first t)) := by
  intro P
  have hw := h.width
  have := offsets w
  have ready := prepare h t
  obtain ⟨s,start,hs⟩ := boot h t _ (uniformStart h.width key coins heap t)
  refine .before start ?_
  have lt := first_lt t
  have aligned : first t % 4 = 0 := Nat.mul_mod_left _ _
  unfold payload damage
  by_cases isLeft : first t < 139264
  · rw [ite_eq_left isLeft,ite_eq_left isLeft]
    exact finish ready (allMain ready (by omega) aligned s hs)
  · rw [ite_eq_right isLeft,ite_eq_right isLeft]
    have idx : 139264+(first t-139264) = first t := by omega
    have go := allSecret ready (i := first t-139264) (by omega)
    rw [idx] at go
    exact finish ready (go s hs)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
