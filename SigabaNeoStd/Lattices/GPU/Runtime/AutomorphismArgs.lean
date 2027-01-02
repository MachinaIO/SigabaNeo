import SigabaNeoStd.Lattices.GPU.Runtime.Negacyclic
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation
import SigabaNeoStd.GPU.PTX.Block.Width
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeRingAutomorphism

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := ringAutomorphism_kernel.body

/-! Substitution X ↦ X^k modulo X^N + 1. The coefficient branch scatters,
the evaluation branch gathers. Nonunits of ℤ/(2N) report status 2. -/
open BitOps Coord

structure Input where
  s : Shape
  eval : Bool
  index : ℕ
  x : ℕ → ℕ

def turn (n k j : ℕ) := j*k%n
def inv (n k : ℕ) := ((k : ZMod n)⁻¹).val

namespace Input
def args (v : Input) :=
  [v.eval.toNat,(Wide.mu v.s.period).1,(Wide.mu v.s.period).2]
def data (v : Input) : Buffer := ⟨8,1,fun _ => v.index⟩
def k (v : Input) := v.data.get 0
def gcd (v : Input) := Nat.gcd v.k v.s.period
def call (v : Input) : Invocation 2 :=
  ⟨v.s.count,v.s.params v.args,![v.data,v.s.matrix v.x],v.s.width,v.s.count,.empty,0⟩

def e (v : Input) (i : ℕ) := v.s.exponent i*v.k%v.s.period
def src (v : Input) (i : ℕ) := v.s.position i (BitReverse.rev v.s.degree (v.e i/2))
def target (v : Input) (i : ℕ) := v.s.j i*v.k%v.s.period
def dst (v : Input) (i : ℕ) :=
  if v.eval then i else combine v.s.degree id (turn v.s.degree v.k) i
def undo (v : Input) (i : ℕ) :=
  if v.eval then i else combine v.s.degree id (turn v.s.degree (inv v.s.degree v.k)) i
def word (v : Input) (i : ℕ) :=
  if v.eval then v.s.atWord v.x (v.src i)
  else
    let x := v.s.residue v.x i
    if v.target i < v.s.degree then x else (v.s.q i-x)%v.s.q i
def value (v : Input) (i : ℕ) := if v.gcd = 1 then v.word (v.undo i) else 0
def status (v : Input) : UInt32 := if v.gcd = 1 then 0 else 2

def initial (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) : Bindings :=
  [(0,t.1.val),(1,256),(2,t.2.val),(3,v.call.blocks),(6,L.outViewsDescAddr),(7,L.statusAddr),
   (8,L.paramsAddr),(9,v.s.rows),(10,v.s.cols),(11,inverse v.s.degree),(12,inverse v.s.limbs),
   (13,v.s.limbs),(14,v.s.degree),(15,low v.s.degree v.s.limbs),(16,v.s.width),
   (17,L.inViewsDescAddr),(20,v.s.period),(21,v.k)]

def regs (v : Input) (L : PtxHeapLayout 2 1) (c i : ℕ) : Bindings :=
  [(44,i),(46,v.s.count),(52,v.call.step),(c,BitReverse.count v.s.degree),(8,L.paramsAddr),
   (11,inverse v.s.degree),(12,inverse v.s.limbs),(13,v.s.limbs),(14,v.s.degree),
   (17,L.inViewsDescAddr),(20,v.s.period),(21,v.k),(33,L.outViewsDescAddr),
   (36,plus L.paramsAddr (low v.s.limbs 24)),(37,(Wide.mu v.s.period).1),
   (48,(Wide.mu v.s.period).2),(49,plus v.s.limbs 10)]

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  if v.s.width = 4 then ⟨66,569,294,249,v.regs L 57⟩ else ⟨340,569,568,471,v.regs L 280⟩

end Input
variable {v : Input} {i n k : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  radix : v.eval = true → v.s.RadixTwo

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low v.s.cols v.s.rows) (low v.s.degree v.s.limbs) =
    v.call.work := Regs.product h.shape

theorem k_lt (v : Input) : v.k < B := v.data.fits _

theorem turn_iso (hn : 0 < n) (hc : k.Coprime n) :
    Iso n (turn n k) (turn n (inv n k)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun _ _ => Nat.mod_lt _ hn,?_⟩
  intro j hj
  rw [turn,turn,Nat.mod_mul_mod,inv,← ZMod.val_natCast n,Nat.cast_mul,Nat.cast_mul,
    ZMod.natCast_zmod_val,mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,mul_one,ZMod.val_natCast,
    Nat.mod_eq_of_lt hj]

theorem coprime (ok : v.gcd = 1) : v.k.Coprime v.s.degree :=
  Nat.Coprime.of_dvd_right (dvd_mul_left ..) (show v.k.Coprime (2*v.s.degree) from ok)

theorem Valid.permutation (h : Valid v) (ok : v.gcd = 1) :
    Iso v.s.count v.dst v.undo ∧ Iso v.s.count v.undo v.dst := by
  cases ev : v.eval
  · have f := turn_iso h.shape.degree (coprime ok)
    have back : Iso v.s.degree (turn v.s.degree (inv v.s.degree v.k))
        (turn v.s.degree v.k) := by
      refine ⟨fun _ _ => Nat.mod_lt _ h.shape.degree,?_⟩
      intro j hj
      simpa only [turn,Nat.mod_mul_mod,Nat.mul_assoc,
        Nat.mul_comm v.k (inv v.s.degree v.k)] using f.undo j hj
    rw [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
    rw [show v.dst = combine v.s.degree id (turn v.s.degree v.k) by
        funext i;simp [Input.dst,ev],
      show v.undo = combine v.s.degree id (turn v.s.degree (inv v.s.degree v.k)) by
        funext i;simp [Input.undo,ev]]
    exact ⟨(Coord.refl _).combine f h.shape.degree,(Coord.refl _).combine back h.shape.degree⟩
  · rw [show v.dst = id by funext i;simp [Input.dst,ev],
      show v.undo = id by funext i;simp [Input.undo,ev]]
    exact ⟨Coord.refl _,Coord.refl _⟩

theorem Valid.target (h : Valid v) (i : ℕ) : v.target i < v.s.period :=
  Nat.mod_lt _ h.shape.period.1

theorem dst_eq (ev : v.eval = false) (i : ℕ) :
    v.s.position i (v.target i%v.s.degree) = v.dst i := by
  rw [Input.dst,ev,ite_eq_right (by decide : false ≠ true),Shape.position_eq,
    Input.target,Nat.mod_mod_of_dvd _ (show v.s.degree ∣ v.s.period from dvd_mul_left ..)]
  rfl

theorem half_lt (h : Valid v) (i : ℕ) : v.e i/2 < v.s.degree := by
  have e : v.e i < 2*v.s.degree := Nat.mod_lt _ h.shape.period.1
  omega

theorem Valid.src (h : Valid v) (hi : i < v.s.count) (ev : v.eval = true) :
    v.src i < v.s.count :=
  h.shape.position hi (BitReverse.rev_lt (h.radix ev) _)

end SigabaNeo.Lattices.GPU.Runtime.Automorphism
