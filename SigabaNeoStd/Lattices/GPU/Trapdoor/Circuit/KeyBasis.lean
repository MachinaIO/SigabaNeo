import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Matrix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Transform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Uniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Towers
import SigabaNeoStd.Crypto.DLog

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyPlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store PtxSym Compiled

variable {C : Context} (s : Shape) (u : Buffers)

/-- Public root constants are computed by repeated squaring at construction
time. The supplied root bytes in the *sample* interface are instead inputs. -/
def table (m : Modulus) (tag k : ℕ) : List (Write C) :=
  let i := k%s.n
  let d := k/s.n
  let w := DLog.powMod m.psi (Roots.exponent s d i) m.p
  let a := Roots.edit s tag d
  ([a i w,a (s.n+i) (Barrett.shoup w m.p)] ++
    if i = 0 then [a (2*s.n) (m.inv s.n),a (2*s.n+1) (Barrett.shoup (m.inv s.n) m.p)]
    else []).map Write.fixed

def roots (m : Modulus) (tag : ℕ) (x : Ram C) :=
  freeze u (Write.scatter x (s.n*2) (table s m tag))

theorem roots_eq (m : Modulus) (tag : ℕ) (x : Ram C) (r : C.Input) :
    view u ((roots s u m tag x).bits r) = Key.root s u m tag (x.read r) := by
  apply save_eq
  apply Write.scatter_eq (Ram.memory x r)
  intro k _
  rw [table,DLog.powMod_eq,List.map_map]
  have e : (Write.edit r ∘ Write.fixed) = id := funext (fun _ ↦ Write.fixed_eq _ _)
  rw [e,List.map_id]
  rfl

def root (m : Modulus) (tag : ℕ) : Kernel u (Key.root s u m tag) where
  gates _ x := roots s u m tag (wires u x)
  correct _ x r := by rw [roots_eq,read_wires]

def complement (p a : ℕ) (y : NatWire C) :=
  let x := lit (C:=C) a
  (mux (x.lt y) (lit (a+p)) x).sub y

theorem complement_eq (p a : ℕ) (y : NatWire C) (r : C.Input) :
    (complement p a y).read r = Subtract.difference p a (y.read r) := by
  simp only [complement,read_sub,read_mux,read_lit,test_lt,decide_eq_true_eq,Subtract.difference]
  split <;> rfl

def column (t : Modulus) (i : ℕ) (x : Ram C) (j : ℕ) : Write C :=
  let b := (Area.tail s i).start+8*Subtract.slot s j
  let a := Subtract.column s t i (j/s.n)
  ⟨6,b,8,complement t.p a (x.word 6 b 8)⟩

def subtract (t : Modulus) (i : ℕ) : Kernel u (Key.subtract s u t i) where
  gates _ x := Write.store u (wires u x) s.cells (fun j ↦ [column s t i (wires u x) j])
  correct _ x r := by
    rw [Write.store_eq (read_wires u x r)]
    apply save_eq
    apply Write.scatter_eq (by rw [read_wires,observe_memory])
    intro j _
    simp only [column,List.map_cons,List.map_nil,Write.edit,complement_eq,Ram.read_word,read_wires]
    rfl

variable {s} (b : Bank) (w : ℕ)

private def finish (v : s.Valid) (t : Modulus) (i : ℕ) :=
  (Ntt.transform (Key.rowNTT s t i) u v).chain (Ntt.transform (Key.tempNTT s t i) u v)
    |>.chain (Matrix.chunk (Key.product s t i) u 0 s.width)
    |>.chain (subtract s u t i)

private def tower (v : s.Valid) (t : Modulus) (i : ℕ) (z : KeyDraw.Source s C w)
    (x : Frame u C) :=
  let a := (root s u t (2+i)).run x
  let y := KeyDraw.uniform s u b t i z a
  y.share (.constant 0 0) fun d _ ↦ (finish u v t i).run d

private theorem tower_eq (v : s.Valid) (t : Modulus) (i : ℕ)
    (z : KeyDraw.Source s C w) (x : Frame u C) (r : C.Input) {k : BitVec w}
    (hz : z.bits r = KeyDraw.records s (KeyDraw.original s b k) ++ k) :
    view u ((tower u b w v t i z x).bits r) =
      Key.prepareOne s u (KeyDraw.original s b k) t i (view u (x.bits r)) := by
  apply shared _ _ _ _ (fun d ↦ view u d =
    Key.prepareOne s u (KeyDraw.original s b k) t i (view u (x.bits r)))
  intro D d y _ hy _
  rw [Pass.run_eq,hy,KeyDraw.uniform_eq s u b t i z _ r hz,Pass.run_eq]
  rfl

/-- Carry only pins for the shared records and the public random tape from
tower to tower. Each transformed frame is computed once. -/
private def loop (v : s.Valid) : List (Modulus × ℕ) →
    {C : Context} → KeyDraw.Source s C w → Frame u C → Frame u C
  | [], _, _, x => x
  | (t,i)::ts, _, z, x => z.share (tower u b w v t i z x) (loop v ts)

private theorem loop_eq (v : s.Valid) (ts : List (Modulus × ℕ))
    (z : KeyDraw.Source s C w) (x : Frame u C) (r : C.Input) {k : BitVec w}
    (hz : z.bits r = KeyDraw.records s (KeyDraw.original s b k) ++ k) :
    view u ((loop u b w v ts z x).bits r) = ts.foldl
      (fun a e ↦ Key.prepareOne s u (KeyDraw.original s b k) e.1 e.2 a) (view u (x.bits r)) := by
  induction ts generalizing C with
  | nil => rfl
  | cons e ts ih =>
    obtain ⟨t,i⟩ := e
    rw [loop,List.foldl_cons]
    apply shared _ _ _ _ (fun d ↦ view u d = ts.foldl
      (fun a e ↦ Key.prepareOne s u (KeyDraw.original s b k) e.1 e.2 a)
      (Key.prepareOne s u (KeyDraw.original s b k) t i (view u (x.bits r))))
    intro D d a y ha hy
    rw [ih a y d (ha.trans hz),hy,tower_eq u b w v t i z x r hz]

def towers (v : s.Valid) :
    Pass u w (fun z B ↦ s.basis.zipIdx.foldl
      (fun x e ↦ Key.prepareOne s u (KeyDraw.original s b z) e.1 e.2 x) B) where
  gates t x := (KeyDraw.prepared s b t).share x (loop u b w v s.basis.zipIdx)
  correct t x r := by
    apply shared _ _ _ _ (fun d ↦ view u d = s.basis.zipIdx.foldl
      (fun a e ↦ Key.prepareOne s u (KeyDraw.original s b (t.bits r)) e.1 e.2 a)
      (view u (x.bits r)))
    intro D d a y ha hy
    rw [loop_eq u b w v _ a y d (ha.trans (KeyDraw.prepared_eq s b t r)),hy]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyPlan
