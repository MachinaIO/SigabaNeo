import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Chunks

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store

variable {u : Buffers} {C : Context} {n m w : ℕ}

theorem shared (a : Word C n) (b : Word C m)
    (f : {D : Context} → Word D n → Word D m → Word D w)
    (r : C.Input) (P : BitVec w → Prop)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D n) (y : Word D m),
      x.bits s = a.bits r → y.bits s = b.bits r → P ((f x y).bits s)) :
    P ((a.share b f).bits r) :=
  step (D:=C.extend n m) ((a.bits r,b.bits r),r) (Word.first ..) (Word.second ..) rfl rfl

/-- A pass on the resident buffers. An optional read-only bus carries the
original key coins across calls. Its fan-out, like that of the previous
pass, is direct wiring. -/
structure Pass (u : Buffers) (n : ℕ) (op : BitVec n → Bank → Bank) where
  gates : {C : Context} → Word C n → Frame u C → Frame u C
  correct : ∀ {C : Context} (a : Word C n) (x : Frame u C) (r : C.Input),
    view u ((gates a x).bits r) = op (a.bits r) (view u (x.bits r))

abbrev Kernel (u : Buffers) (op : Bank → Bank) := Pass u 0 (fun _ ↦ op)

namespace Pass
variable {f g : BitVec n → Bank → Bank}

def skip (u : Buffers) (n : ℕ) : Pass u n (fun _ x ↦ x) where
  gates _ x := x
  correct _ _ _ := rfl

def chain (a : Pass u n f) (b : Pass u n g) : Pass u n (fun t x ↦ g t (f t x)) where
  gates t x := t.share (a.gates t x) b.gates
  correct t x r := by
    apply shared _ _ _ _ (fun z ↦ view u z = g (t.bits r) (f (t.bits r) (view u (x.bits r))))
    intro D s k y hk hy
    rw [b.correct,hk,hy,a.correct]

def sequence {α : Type} (ops : α → BitVec n → Bank → Bank)
    (make : ∀ i, Pass u n (ops i)) (l : List α) :
    Pass u n (fun a x ↦ l.foldl (fun b i ↦ ops i a b) x) :=
  match l with
  | [] => skip u n
  | i :: is => (make i).chain (sequence ops make is)

def lift {op : Bank → Bank} (n : ℕ) (k : Kernel u op) :
    Pass u n (fun _ ↦ op) where
  gates _ x := k.gates (.constant 0 0) x
  correct _ x r := k.correct _ x r

def chunks (count : ℕ) (op : ℕ → ℕ → Bank → Bank) (make : ∀ i j, Kernel u (op i j)) :
    Kernel u (splitRows count op) :=
  sequence (fun i _ ↦ op (i*65535) (min 65535 (count-i*65535)))
    (fun i ↦ make (i*65535) (min 65535 (count-i*65535))) (List.range ((count+65534)/65535))

def run {op : Bank → Bank} (k : Kernel u op) (x : Frame u C) :=
  k.gates (.constant 0 0) x

theorem run_eq {op : Bank → Bank} (k : Kernel u op) (x : Frame u C) (r : C.Input) :
    view u ((k.run x).bits r) = op (view u (x.bits r)) := k.correct _ _ _

end Pass

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
