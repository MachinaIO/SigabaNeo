import VerifiedGate.Frame
import VerifiedGate.Existence

/-! Sequential composition at the CUDA host boundary, with a reset before each launch. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates
open Turing
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- A single host path. The callback is either the CUDA driver or the
relation of all coherence-last values in admitted Lachesis executions. -/
def callM {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (xs : Array Bool) (s : Frame) (g : Image) : M Frame := do
  let y ← send (makePacket xs s g)
  return advance s g.index (decode y)

def streamM {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (n : Nat) (gs : List Image) (x coins : List Bool) : M (List Bool) := do
  let s ← gs.foldlM (callM send x.toArray) (start n coins)
  return s.stack.reverse

/-- Nondeterministic outcomes of the same host code. A failed launch has no
successful outcome. The theorem below includes existence for every stream. -/
def Outcomes (α : Type) := α → Prop

instance : Monad Outcomes where
  pure a := fun b => b = a
  bind r f := fun b => ∃ a, r a ∧ f a b

def executeAt (a : Address) (p : Packet) : Outcomes Nat := Produces a p

variable {n : Nat}

theorem packets (a : Address) (xs : Array Bool) (s : Frame) (g : Gate n) :
    let p := makePacket xs s (compileGate g)
    (launch a p).Admits kernel ∧ ((launch a p).prog kernel).Safe ∧
      ∃! y, Produces a p y := by
  have h := packet_valid xs s g
  exact ⟨admits h a,safe a h,_,(produces_iff a h _).mpr rfl,fun y hy => (produces_iff a h y).mp hy⟩

theorem all_steps (a : Address) (xs : Array Bool) (gs : List (Gate n)) (s t : Frame) :
    ((gs.map compileGate).foldlM (callM (executeAt a) xs) s : Outcomes Frame) t ↔
      t = (gs.map compileGate).foldl (step xs) s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    let k := compileGate g
    let p := makePacket xs s k
    change (∃ s', (∃ y, Produces a p y ∧ s' = advance s k.index (decode y)) ∧
      ((gs.map compileGate).foldlM (callM (executeAt a) xs) s' : Outcomes Frame) t) ↔
      t = (gs.map compileGate).foldl (step xs) (step xs s k)
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,ht⟩
      rw [(produces_iff a (packet_valid xs s g) y).mp hy] at ht
      exact (ih _).mp ht
    · intro ht
      exact ⟨_,⟨p.answer,(produces_iff a (packet_valid xs s g) _).mpr rfl,rfl⟩,(ih _).mpr ht⟩

theorem stream_iff (a : Address) (gs : List (Gate n)) (x c y : List Bool) :
    streamM (executeAt a) n (gs.map compileGate) x c y ↔
      y = interpret n (gs.map compileGate) x c := by
  change (∃ t : Frame, ((gs.map compileGate).foldlM (callM (executeAt a) x.toArray)
    (start n c) : Outcomes Frame) t ∧ y = t.stack.reverse) ↔ _
  simp only [all_steps,exists_eq_left]
  rfl

variable {s : Stage} (C : Circuit s)

def deviceStage (x c : List Bool) :=
  interpret C.cells (C.gates.map compileGate) x c

theorem stages (a : Address) (x c y : List Bool) :
    streamM (executeAt a) C.cells (C.gates.map compileGate) x c y ↔
      y = deviceStage C x c :=
  stream_iff _ _ _ _ _

theorem stage_correct (x c : List Bool) (hx : x.length ≤ s.inputBound)
    (hc : c.length = s.coinCount) :
    deviceStage C x c = s.eval x c :=
  (interpret_eq C.gates x c).trans (C.computes x c hx hc)

theorem runs_iff (a : Address) (x c y : List Bool) (hx : x.length ≤ s.inputBound)
    (hc : c.length = s.coinCount) :
    streamM (executeAt a) C.cells (C.gates.map compileGate) x c y ↔ y = s.eval x c := by
  rw [stages,stage_correct C x c hx hc]

#print axioms packets
#print axioms all_steps
#print axioms runs_iff

end VerifiedGate
