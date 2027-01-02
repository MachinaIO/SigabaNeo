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
  gates _ x := freeze u (Write.scatter (wires u x) s.cells
    (fun j ↦ [column s t i (wires u x) j]))
  correct _ x r := by
    apply save_eq
    apply Write.scatter_eq (by rw [read_wires,observe_memory])
    intro j _
    simp only [column,List.map_cons,List.map_nil,Write.edit,complement_eq,Ram.read_word,read_wires]
    rfl

variable {s} (v : s.Valid) (b : Bank) (w : ℕ)

def original (s : Shape) (b : Bank) (t : BitVec w) :=
  (keyStart s b (Driver.bytes t)).tape 0

def tower (v : s.Valid) (t : Modulus) (i : ℕ) :
    Pass u w (fun z ↦ Key.prepareOne s u (original w s b z) t i) :=
  (Pass.lift w (root s u t (2+i))).chain (KeyDraw.uniform s u b t i w)
    |>.chain (Pass.lift w (Ntt.transform (Key.rowNTT s t i) u v))
    |>.chain (Pass.lift w (Ntt.transform (Key.tempNTT s t i) u v))
    |>.chain (Pass.lift w (Matrix.chunk (Key.product s t i) u 0 s.width))
    |>.chain (Pass.lift w (subtract s u t i))

def towers (v : s.Valid) :
    Pass u w (fun z B ↦ s.basis.zipIdx.foldl
      (fun x e ↦ Key.prepareOne s u (original w s b z) e.1 e.2 x) B) :=
  Pass.sequence (fun e : Modulus × ℕ ↦ fun z ↦ Key.prepareOne s u (original w s b z) e.1 e.2)
    (fun e ↦ tower u b w v e.1 e.2) s.basis.zipIdx

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyPlan
