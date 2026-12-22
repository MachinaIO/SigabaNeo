import ExpLUT.DigitNTT
import ExpLUT.MacMath

/-! The production peMul forward and inverse transforms. The inverse input is an arbitrary frequency vector. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace ProductNTT
open Switch (Tower unroll Gives width exponent Input)


def inv (t : Tower) := t.layer true (fun i => t.x i % t.q)
def scale (t : Tower) (i : Nat) := inv t 4 i * t.scale % t.q
def inverse (t : Tower) (i : Nat) := scale t i * t.weight ((32-i)%32) % t.q
def result (t : Tower) (back : Bool) := if back then inverse t else t.forward

private theorem invPair (r : Tower) (s i : Nat) (low : i%(2*width true s) < width true s) :
    (inv r (s+1) i,inv r (s+1) (i+width true s)) =
      nttPair true (inv r s i) (inv r s (i+width true s))
        (r.weight (exponent true s i)) r.q := by
  let h := width true s
  have big : ¬ (i+h)%(2*h) < h := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show h < 2*h by unfold h; omega),
      Nat.mod_eq_of_lt (show i%(2*h)+h < 2*h by unfold h; omega)]
    omega
  simp only [inv,Tower.layer,h] at *
  simp only [low,big,ite_true,ite_false,Nat.add_sub_cancel,Prod.mk.eta]

end ProductNTT
open ProductNTT
open Switch (Tower width exponent)

theorem ProductNTT.invLT {r : Tower} (ok : r.Good) (s i : Nat) : inv r s i < r.q := by
  cases s with
  | zero => exact Nat.mod_lt _ ok.1
  | succ =>
    simp only [inv,Tower.layer,nttPair,ite_true]
    split <;> exact Nat.mod_lt _ ok.1

theorem ProductNTT.inversePair {r : Tower} (ok : r.Good) (s i : Nat)
    (low : i%(2*width true s) < width true s) :
    let x := inv r s i
    let y := inv r s (i+width true s)
    let j := exponent true s i
    let z := shoup y (r.weight j) (r.pre j) r.q
    (sum x z r.q,diff x z r.q) = (inv r (s+1) i,inv r (s+1) (i+width true s)) := by
  dsimp only
  rw [invPair r s i low]
  have hx := invLT ok s i
  have hy := invLT ok s (i+width true s)
  have hw := ((switch_bounds ok).1 (exponent true s i)).1
  simp only [Tower.pre,nttPair,ite_true]
  rw [shoup_eq hy hw ok.2.1,sum_eq hx (Nat.mod_lt _ ok.1) ok.2.1,
    diff_eq hx (Nat.mod_lt _ ok.1) ok.2.1]


#print axioms ProductNTT.invLT
#print axioms ProductNTT.inversePair

namespace ProductNTT
open Switch (Input)
inductive Ptr where
  | src | dst | ring | j | q | root | norm
deriving DecidableEq

structure Params where
  src : Nat
  dst : Nat
  ring : Nat
  j : Nat

def Params.atPtr (p : Params) : Ptr → Nat
  | .src => p.src
  | .dst => p.dst
  | .j => p.j
  | .ring => p.ring
  | .norm => p.ring+16*p.j
  | .q => p.ring+8*p.j
  | .root => p.ring+512*p.j

structure Spec where
  L : Nat
  back : Bool

def Spec.first (c : Spec) := if c.back then if c.L = 4 then 2884 else 2305
  else if c.L = 4 then 837 else 782
def Spec.reg (c : Spec) : Ptr → Nat
  | .src => if c.back then if c.L=4 then 2881 else 12 else c.first-2
  | .dst => if c.back then c.first-4 + (if c.L=4 then 0 else 1) else c.first-1
  | .ring => if c.L=4 then 19 else 21
  | .j => c.first-5
  | .norm => c.first-2
  | .q => if c.back then c.first-1 else c.first+16
  | .root => if c.back then (if c.L=4 then 19 else 21) else c.first+19
def Spec.qreg (c : Spec) := c.first+(if c.back then 15 else 17)
def Spec.next (c : Spec) := if c.L = 4 then 3177 else 2963

inductive Signal where
  | ptr (b : Ptr)
  | read (f : Input)
  | fwd (s i : Nat)
  | dit (s i : Nat)
  | scaled (i : Nat)
  | finish (i : Nat)
  | next
deriving DecidableEq

def Signal.value (p : Params) (t : Tower) : Signal → Nat
  | .ptr b => p.atPtr b
  | .read f => f.value t
  | .fwd s i => t.level false s i
  | .dit s i => inv t s i
  | .scaled i => scale t i
  | .finish i => inverse t i
  | .next => add (p.atPtr .root) 512

abbrev Book := List (Nat × Signal)
def Known (p : Params) (t : Tower) (s : S) (bk : Book) := ∀ z ∈ bk, s.regs z.1 = some (z.2.value p t)
def Before (d : Nat) (bk : Book) := ∀ z ∈ bk, z.1 < d

def specBase : Input → Ptr
  | .q => .q
  | .source _ | .shuffled _ => .src
  | .weight i | .pre i => if i = 32 then .norm else .root

def disp (L : Nat) : Input → Int
  | .source i => 8*i
  | f => f.off L

def space : Input → Win
  | .source _ => .sp .local
  | _ => .sp .global

def access (p : Params) (t : Tower) (L : Nat) (f : Input) :=
  Access.read (space f) 8 (address (p.atPtr (specBase f)) (disp L f)) (f.value t)

inductive Node where
  | shift (b : Ptr) (n : Nat)
  | read (f : Input)
  | src (i : Nat)
  | twist (i x w : Nat)
  | pair (s i x y w : Nat)
  | rev (s i x y w : Nat)
  | norm (i x w : Nat)
  | finalMul (i x w : Nat)
  | forward (i x : Nat)
  | store (i x : Nat)
  | advance
deriving DecidableEq

def Node.count : Node → Nat
  | .shift .. => 2
  | .read .. | .src .. | .advance => 1
  | .twist .. | .norm .. | .finalMul .. => 7
  | .pair .. | .rev .. => 16
  | .forward .. | .store .. => 0

def Node.body (c : Spec) (d : Nat) : Node → Code
  | .shift _ n => [(none,.alu (.mulWide 32 true) d [.reg (c.reg .j),.imm n]),
    (none,.alu (.add 64) (d+1) [.reg (c.reg .ring),.reg d])]
  | .read f => [(none,.ld .weak (space f) 8 [d] (.disp (c.reg (specBase f)) 64 (disp c.L f)))]
  | .src i => [(none,.ld .weak (.sp .local) 8 [d] (.disp (c.reg .src) 64 (8*i)))]
  | .twist _ x w | .norm _ x w | .finalMul _ x w => Switch.mulCode d x w (w+1) c.qreg
  | .pair _ _ x y w => Switch.fwdCode d x y w (w+1) c.qreg
  | .rev _ _ x y w => Switch.revCode d x y w (w+1) c.qreg
  | .forward i x | .store i x =>
    [(none,.st .weak (.sp .local) 8 (.disp (c.reg .dst) 64 (8*i)) [.reg x])]
  | .advance => [(none,.alu (.add 64) d [.reg (c.reg .root),.imm 512])]

def Node.events (c : Spec) (p : Params) (t : Tower) : Node → List Access
  | .read f => [access p t c.L f]
  | .src i => [access p t c.L (.source i)]
  | .forward i _ => [.localWord (address p.dst (8*i)) (t.forward i)]
  | .store i _ => [.localWord (address p.dst (8*i)) (inverse t i)]
  | _ => []

def factors (c : Spec) (w z : Nat) : Book :=
  [(c.qreg,.read .q),(w,.read (.weight z)),(w+1,.read (.pre z))]

def Node.needs (c : Spec) : Node → Book
  | .shift .. => [(c.reg .j,.ptr .j),(c.reg .ring,.ptr .ring)]
  | .read f => [(c.reg (specBase f),.ptr (specBase f))]
  | .src _ => [(c.reg .src,.ptr .src)]
  | .twist i x w => (x,.read (.source i)) :: factors c w i
  | .pair s i x y w => (x,.fwd s i) :: (y,.fwd s (i+width false s)) :: factors c w (exponent false s i)
  | .rev s i x y w => (x,.dit s i) :: (y,.dit s (i+width true s)) :: factors c w (exponent true s i)
  | .norm i x w => (x,.dit 4 i) :: factors c w 32
  | .finalMul i x w => (x,.scaled i) :: factors c w ((32-i)%32)
  | .forward i x => [(c.reg .dst,.ptr .dst),(x,.fwd 4 i)]
  | .store i x => [(c.reg .dst,.ptr .dst),(x,.finish i)]
  | .advance => [(c.reg .root,.ptr .root)]

def Node.writes (d : Nat) : Node → Book
  | .shift b _ => [(d+1,.ptr b)]
  | .read f => [(d,.read f)]
  | .src i => [(d,.dit 0 i)]
  | .twist i .. => [(d+6,.fwd 0 i)]
  | .pair s i .. => [(d+8,.fwd (s+1) i),(d+15,.fwd (s+1) (i+width false s))]
  | .rev s i .. => [(d+15,.dit (s+1) i),(d+11,.dit (s+1) (i+width true s))]
  | .norm i .. => [(d+6,.scaled i)]
  | .finalMul i .. => [(d+6,.finish i)]
  | .advance => [(d,.next)]
  | _ => []

def Node.valid : Node → Bool
  | .shift .q n => n == 8
  | .shift .root n => n == 512
  | .shift .. => false
  | .src i | .twist i .. => i < 16
  | .pair s i .. => i%(2*width false s) < width false s
  | .rev s i .. => i%(2*width true s) < width true s
  | _ => true

def body (c : Spec) : Nat → List Node → Code
  | _, [] => []
  | d, g::gs => g.body c d ++ body c (d+g.count) gs

def events (c : Spec) (p : Params) (t : Tower) (gs : List Node) := gs.flatMap (Node.events c p t)

def initial (c : Spec) : Book :=
  (if c.back then [Ptr.src,.dst,.root,.q,.norm] else [.src,.dst,.ring,.j]).map (fun b => (c.reg b,.ptr b))

def validate (c : Spec) : Nat → Book → List Node → Bool
  | _, bk, [] => !c.back || decide ((c.next,Signal.next) ∈ bk)
  | d, bk, g::gs =>
    g.valid && (g.needs c).all (fun z => decide (z ∈ bk)) &&
    (g.writes d).all (fun z => decide (z.1 < d+g.count)) &&
    validate c (d+g.count) (g.writes d ++ bk) gs

end ProductNTT
end ExpLUT
