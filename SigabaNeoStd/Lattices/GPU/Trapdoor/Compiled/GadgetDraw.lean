import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCorrection

/-! # From the stage inputs to a sampled digit or failure -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 49152
set_option maxHeartbeats 6300000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def digit (b : Stage p) (tape : WordTape) (pos : ℕ) :=
  if b.outside then none else if b.divisor ≤ b.corrected.2 then none
  else (b.draw tape).sample pos

def outcome (b : Stage p) (tape : WordTape) (pos i : ℕ) :=
  b.sampled i (b.digit tape pos)

theorem Valid.digit_bounds (h : b.Valid) {d : Digit} (ok : b.digit tape pos = some d) :
    d.value < 2^64 ∧ d.pos < 2^38 := by
  unfold digit at ok
  split_ifs at ok <;> first | contradiction | exact (h.draw tape).result ok

theorem Valid.obtainDigit {g : Goal p b.row} (h : b.Valid) (access : Allows g)
    (f : Source p g.heap tape M) (hp : pos < 2^38)
    (tail : ∀ N, (∀ l, ¬p.workspace b.row l → M l = N l) →
      Complete g N (Octet.At p (b.outcome tape pos))) :
    Complete g M (Octet.At p (fun i => b.enter i pos)) := by
  have hc (u : p.Id) : Screen.At .gadget (p.prog g.heap) u := rfl
  have first (t : p.Id) (i : ℕ) := h.estimate (M:=M) (hc t) pos i
  unfold outcome at tail
  unfold digit at tail
  by_cases bad : b.outside = true
  · simp only [ite_eq_left bad] at first tail
    exact (tail M (fun _ _ => rfl)).pure fun t => first t _
  simp only [ite_eq_right bad] at first tail
  have last (t : p.Id) (i : ℕ) :=
    (first t i).chain (h.correct (hc t) tape pos i)
  by_cases fail : b.divisor ≤ b.corrected.2
  · simp only [ite_eq_left fail] at last tail
    exact (tail M (fun _ _ => rfl)).pure fun t => last t _
  simp only [ite_eq_right fail] at last tail
  have ok : Complete g M (Octet.At p ((b.draw tape).initialized pos)) :=
    (h.draw tape).sample (g:=g) (M:=M) access f hp (fun N ch => tail N ch)
  exact ok.pure (v:=fun i => b.enter i pos) (fun t => last t (lane t))
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
