import ExpLUT.MacALU
import ExpLUT.SwitchOps

/-! A typed schedule for the shared 2490-instruction multiply-accumulate.
Each read names a field and each ALU block names the mathematical value
it leaves in a fresh register. Register dependencies are checked separately. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Mac
open Switch (Tower width exponent Gives)

def first (L : Nat) := if L = 4 then 1102 else 1196
def qreg (L : Nat) := first L+33

inductive Base where
  | src | digit | dest | limb | ring | prior | shift | primes | roots | norm | acc
deriving DecidableEq

def Base.reg (L : Nat) : Base → Nat
  | .src => first L-3
  | .digit => first L-1
  | .dest => first L-2
  | .limb => if L = 4 then 1086 else 1188
  | .ring => if L = 4 then 16 else 15
  | .prior => if L = 4 then 1093 else 13
  | .shift => first L-4
  | .primes => first L+32
  | .roots => first L+35
  | .norm => first L+2150
  | .acc => first L+2393

structure Addr where
  src : Nat
  digit : Nat
  dest : Nat
  j : Nat
  ring : Nat
  prior : Nat
  shift : Nat

def Addr.advance (p : Addr) (n : Nat) :=
  AluOp.apply (.add 64) [p.ring,AluOp.apply (.mulWide 32 true) [p.j,n]]

def Addr.atBase (p : Addr) : Base → Nat
  | .src => p.src
  | .digit => p.digit
  | .dest => p.dest
  | .limb => p.j
  | .ring => p.ring
  | .prior => p.prior
  | .shift => p.shift
  | .primes => p.advance 8
  | .roots => p.advance 512
  | .norm => p.advance 16
  | .acc => AluOp.apply (.add 64) [p.prior,p.shift]

inductive Field where
  | q | recip | residue | weight (z : Nat) | pre (z : Nat)
  | src (i : Nat) | digit (i : Nat) | acc (i : Nat)
deriving DecidableEq

def Field.base : Field → Base
  | .q | .recip | .residue => .primes
  | .weight z | .pre z => if z = 32 then .norm else .roots
  | .src _ => .src
  | .digit _ => .digit
  | .acc _ => .acc

def Field.space : Field → Win
  | .digit _ | .acc _ => .sp .local
  | _ => .sp .global

def Field.off (L : Nat) : Field → Int
  | .q => 0
  | .recip => if L = 4 then 6912 else 15456
  | .residue => if L = 4 then 6976 else 15568
  | .weight z => Switch.Input.off L (.weight z)
  | .pre z => Switch.Input.off L (.pre z)
  | .src i | .digit i | .acc i => 8*i

def Field.value (r : Row) : Field → Nat
  | .q => r.a.q
  | .recip => r.recip
  | .residue => r.residue
  | .weight z => r.a.weight z
  | .pre z => r.a.pre z
  | .src i => r.a.x i
  | .digit i => r.y i
  | .acc i => r.acc i

inductive Wire where
  | ptr (b : Base)
  | input (f : Field)
  | forward (right : Bool) (stage i : Nat)
  | low (i : Nat)
  | pre (i : Nat)
  | inverse (stage i : Nat)
  | scaled (i : Nat)
  | term (i : Nat)
  | out (i : Nat)
deriving DecidableEq

def Wire.value (p : Addr) (r : Row) : Wire → Nat
  | .ptr b => p.atBase b
  | .input f => f.value r
  | .forward right s i => (r.side right).level false s i
  | .low i => lo r.residue ((r.side true).forward i)
  | .pre i => factor ((r.side true).forward i) r.a.q r.recip r.residue
  | .inverse s i => r.inv s i
  | .scaled i => r.scale i
  | .term i => r.term i
  | .out i => r.out i

abbrev Book := List (Nat × Wire)
def Known (p : Addr) (r : Row) (s : S) (bk : Book) := ∀ z ∈ bk, s.regs z.1 = some (z.2.value p r)
def Before (d : Nat) (bk : Book) := ∀ z ∈ bk, z.1 < d

def initial (L : Nat) : Book := ([.src,.digit,.dest,.limb,.ring,.prior,.shift] : List Base).map
  (fun b => (b.reg L,.ptr b))

inductive Node where
  | addr (b : Base) (stride : Nat)
  | prior
  | read (f : Field)
  | twist (right : Bool) (i x w : Nat)
  | fwd (right : Bool) (s i x y w : Nat)
  | low (i y : Nat)
  | factor (i z y : Nat)
  | mul (i x y u : Nat)
  | rev (s i x y w : Nat)
  | scale (i x : Nat)
  | finish (i x w : Nat)
  | sum (i x a : Nat)
  | save (i x : Nat)
deriving DecidableEq

def Node.count : Node → Nat
  | .addr .. => 2
  | .prior | .read .. | .low .. => 1
  | .twist .. | .scale .. | .finish .. => 7
  | .fwd .. | .rev .. => 16
  | .factor .. => 8
  | .mul .. => 10
  | .sum .. => 4
  | .save .. => 0

def Node.body (L d : Nat) : Node → Code
  | .addr _ n => [(none,.alu (.mulWide 32 true) d [.reg (Base.limb.reg L),.imm n]),
      (none,.alu (.add 64) (d+1) [.reg (Base.ring.reg L),.reg d])]
  | .prior => [(none,.alu (.add 64) d [.reg (Base.prior.reg L),.reg (Base.shift.reg L)])]
  | .read f => [(none,.ld .weak f.space 8 [d] (.disp (f.base.reg L) 64 (f.off L)))]
  | .twist _ _ x w | .finish _ x w => Switch.mulCode d x w (w+1) (qreg L)
  | .fwd _ _ _ x y w => Switch.fwdCode d x y w (w+1) (qreg L)
  | .low _ y => [(none,.alu (.mulLo 64) d [.reg (first L+1317),.reg y])]
  | .factor _ z y => factorTail d z (first L+1319) y (qreg L)
  | .mul _ x y u => productCode d x y u (qreg L)
  | .rev _ _ x y w => Switch.revCode d x y w (w+1) (qreg L)
  | .scale _ x => Switch.mulCode d x (first L+2151) (first L+2152) (qreg L)
  | .sum _ x a => sumCode d x a (qreg L)
  | .save i x => [(none,.st .weak (.sp .local) 8 (.disp (Base.dest.reg L) 64 (8*i)) [.reg x])]

def Field.access (L : Nat) (p : Addr) (r : Row) (f : Field) :=
  Access.read f.space 8 (address (p.atBase f.base) (f.off L)) (f.value r)

def Node.events (L : Nat) (p : Addr) (r : Row) : Node → List Access
  | .read f => [f.access L p r]
  | .save i _ => [.localWord (address p.dest (8*i)) (r.out i)]
  | _ => []

def baseKey (L : Nat) (b : Base) : Nat × Wire := (b.reg L,.ptr b)
def qKey (L : Nat) : Nat × Wire := (qreg L,.input .q)
def factors (L w z : Nat) : Book :=
  [qKey L,(w,.input (.weight z)),(w+1,.input (.pre z))]

def Node.needs (L : Nat) : Node → Book
  | .addr .. => [baseKey L .limb,baseKey L .ring]
  | .prior => [baseKey L .prior,baseKey L .shift]
  | .read f => [baseKey L f.base]
  | .twist right i x w =>
    (x,.input (if right then .digit i else .src i)) :: factors L w i
  | .fwd right s i x y w => (x,.forward right s i) ::
      (y,.forward right s (i+width false s)) :: factors L w (exponent false s i)
  | .low i y => [(first L+1317,.input .residue),(y,.forward true 4 i)]
  | .factor i z y => [(z,.low i),(first L+1319,.input .recip),(y,.forward true 4 i),qKey L]
  | .mul i x y u => [(x,.forward false 4 i),(y,.forward true 4 i),(u,.pre i),qKey L]
  | .rev s i x y w => (x,.inverse s i) ::
      (y,.inverse s (i+width true s)) :: factors L w (exponent true s i)
  | .scale i x => (x,.inverse 4 i) :: factors L (first L+2151) 32
  | .finish i x w => (x,.scaled i) :: factors L w ((32-i)%32)
  | .sum i x a => [(x,.term i),(a,.input (.acc i)),qKey L]
  | .save i x => [baseKey L .dest,(x,.out i)]

def Node.writes (d : Nat) : Node → Book
  | .addr b _ => [(d+1,.ptr b)]
  | .prior => [(d,.ptr .acc)]
  | .read f => [(d,.input f)]
  | .twist right i .. => [(d+6,.forward right 0 i)]
  | .fwd right s i .. => [(d+8,.forward right (s+1) i),(d+15,.forward right (s+1) (i+width false s))]
  | .low i .. => [(d,.low i)]
  | .factor i .. => [(d+7,.pre i)]
  | .mul i .. => [(d+9,.inverse 0 i)]
  | .rev s i .. => [(d+15,.inverse (s+1) i),(d+11,.inverse (s+1) (i+width true s))]
  | .scale i .. => [(d+6,.scaled i)]
  | .finish i .. => [(d+6,.term i)]
  | .sum i .. => [(d+3,.out i)]
  | .save .. => []

def Node.valid : Node → Bool
  | .addr b n => (b == .primes && n == 8) || (b == .roots && n == 512) || (b == .norm && n == 16)
  | .twist _ i .. | .sum i .. => i < 16
  | .fwd _ s i .. => i%(2*width false s) < width false s
  | .rev s i .. => i%(2*width true s) < width true s
  | _ => true

end Mac
end ExpLUT
