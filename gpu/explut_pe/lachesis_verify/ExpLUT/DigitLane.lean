import ExpLUT.DigitRound

/-! Mathematical digit lane and its exact ordered accesses. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

structure Lane where
  L : Nat
  ring : Nat
  src : Nat
  dst : Nat
  count : Nat
  i : Nat
  q : Nat → Nat
  root : Nat → Nat
  x : Nat → Nat

def Lane.d (p : Lane) := p.i / (6*p.L)
def Lane.k (p : Lane) := p.i % (6*p.L)
def Lane.which (p : Lane) := p.k % (3*p.L)
def Lane.limb (p : Lane) := p.which / 3
def Lane.countAt (p : Lane) := p.which % 3
def Lane.polyAt (p : Lane) := p.d+3*p.L+(p.k/(3*p.L))*(6*p.L)
def Lane.origin (p : Lane) := p.src+p.polyAt*bytes p.L+128*p.limb
def Lane.input (p : Lane) (z : Nat) := centered (p.x z) (p.q p.limb)
def Lane.bal (p : Lane) (z : Nat) := pick (p.input z) p.countAt
def Lane.val (p : Lane) (j z : Nat) := ((p.bal z) % (p.q j : Int)).toNat
def Lane.tower (p : Lane) (j : Nat) : Tower := ⟨p.q j,p.root j,0,0,p.val j⟩

def Lane.reduced (p : Lane) (i : Nat) := if i < 16*p.L then p.val (i/16) (i%16) else 0
def Lane.output (p : Lane) (i : Nat) :=
  if i < 16*p.L then (p.tower (i/16)).forward (i%16) else 0
def Lane.offset (p : Lane) := p.i*bytes p.L

structure Lane.Ready (p : Lane) : Prop where
  shape : p.L = 4 ∨ p.L = 7
  size : p.count = 3*p.L*(6*p.L)
  active : p.i < p.count
  ring : p.ring + 1056*p.L ≤ B
  src : p.origin + 128 ≤ B
  dst : p.dst + p.offset + bytes p.L ≤ B
  modulus : ∀ j < p.L, 512 < p.q j ∧ p.q j < 2^31
  canonical : ∀ z < 16, p.x z < p.q p.limb

def Lane.args (p : Lane) := [
  Access.read (.sp .param) 4 524288 p.count,
  .read (.sp .param) 8 262152 p.src,
  .read (.sp .param) 8 262144 p.ring]

def Lane.writeDigit (p : Lane) (z j : Nat) :=
  (if p.bal z < 0 then [Access.read (.sp .global) 8 (p.ring+8*j) (p.q j)] else []) ++
    [.localWord (depot+8*(16*j+z)) (p.val j z)]

def Lane.coeffAt (p : Lane) (z : Nat) :=
  Access.read (.sp .global) 8 (p.origin+8*z) (p.x z) :: unroll (p.writeDigit z) 0 p.L

def Lane.ptr (p : Lane) (j r : Nat) :=
  if r = 7 then depot+128*j else
  if r = 9 then depot+bytes p.L+128*j else
  if r = 16 then p.ring+512*j else p.ring+8*j

def Lane.roundAt (p : Lane) (j : Nat) := events p.L (p.ptr j) (p.tower j) (nodes p.L)

def Lane.moveIn (p : Lane) (i : Nat) := [Access.read (.sp .local) 8 (depot+8*i) (p.reduced i)]
def Lane.moveOut (p : Lane) (i : Nat) := [Access.localWord (depot+8*(words p.L+i)) (p.reduced i)]
def Lane.readAt (p : Lane) (i : Nat) := [Access.read (.sp .local) 8 (depot+8*i) (p.output i)]
def Lane.storeAt (p : Lane) (i : Nat) := [Access.write (p.dst+p.offset+8*i) (p.output i)]

def Lane.final (p : Lane) := Access.read (.sp .param) 8 262160 p.dst ::
  (unroll p.readAt 0 (words p.L) ++ unroll p.storeAt 0 (words p.L))

def Lane.qRead (p : Lane) := Access.read (.sp .global) 8 (p.ring+8*p.limb) (p.q p.limb)

def Lane.trace (p : Lane) :=
  p.args ++ unroll Switch.clearAt 0 (words p.L) ++ [p.qRead] ++ unroll p.coeffAt 0 16 ++
  unroll p.moveIn 0 (words p.L) ++ unroll p.moveOut 0 (words p.L) ++
  unroll Switch.clearAt 0 (words p.L) ++ unroll p.roundAt 0 p.L ++ p.final

def rest (L : Nat) := copy L ++ (wipe L ++ (loop L ++ finish L))
def outputs (L : Nat) := emit L ++ (back L ++ rest L)
def coeffTail (L : Nat) (mark : Guard Reg × Instr Reg) := coeff L mark ++ rest L

structure Targets (L : Nat) (mark : Guard Reg × Instr Reg) (c : Code) : Prop where
  clear : c.drop 32 = Digit.clear L ++ (prep L ++ coeffTail L mark)
  coeff : c.drop 56 = coeffTail L mark
  rounding : c.drop 150 = Digit.rounding ++ outputs L
  emit : c.drop 208 = outputs L
  wipe : c.drop (wipeAt L) = Digit.wipe L ++ (loop L ++ finish L)
  loop : c.drop (towerAt L) = Digit.loop L ++ finish L
  exit : c[exitAt L]? = some (none,.exit)

end Digit
open Digit

theorem digit_targets {L} (shape : L = 4 ∨ L = 7) (mark) :
    Targets L mark (program L mark) := by
  rcases shape with rfl|rfl <;> constructor <;> rfl

theorem digit_sizes {p : Lane} (ok : p.Ready) :
    p.count ≤ 882 ∧ p.k < 6*p.L ∧ p.which < 3*p.L ∧ p.limb < p.L ∧ p.countAt < 3 ∧
    p.d < 3*p.L ∧ p.polyAt < 12*p.L := by
  have hi := ok.active
  have size := ok.size
  unfold Lane.polyAt Lane.countAt Lane.limb Lane.which Lane.d Lane.k
  rcases ok.shape with h|h <;> rw [h] at size ⊢ <;> simp only [size] at hi <;> omega

theorem digit_small {p : Lane} (ok : p.Ready) {i} (hi : i < 16) :
    InRange (p.input i) := by
  have q := ok.modulus p.limb (digit_sizes ok).2.2.2.1
  have x := ok.canonical i hi
  simp only [Lane.input,centered,InRange]
  split <;> omega

theorem digit_good {p : Lane} (ok : p.Ready) {j} (hj : j < p.L) :
    (p.tower j).Good := by
  have q := ok.modulus j hj
  refine ⟨by change 0 < p.q j; omega,by change 2*p.q j < 2^64; omega,
    by change 0 < p.q j; omega,by change 0 < 32; decide,?_⟩
  intro z _
  have h := Int.emod_lt_of_pos (p.bal z) (show (0 : Int) < p.q j by omega)
  change (p.bal z % (p.q j : Int)).toNat < p.q j
  omega

#print axioms digit_targets
#print axioms digit_sizes
#print axioms digit_small
#print axioms digit_good
end ExpLUT
