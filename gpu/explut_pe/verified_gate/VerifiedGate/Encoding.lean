import VerifiedGate.Code
import PE.ExpLUT.Practical.GateProgram

/-! A gate has eighteen input states. Each of the two 54-bit tables contains
nine six-bit answers in increasing order of (input, cell) tags. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def tag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def untag : Nat → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

def writeTag : Option (Option Bool) → Nat
  | none => 0
  | some b => 1 + tag b

def encode (r : Result) :=
  r.acc.toNat + 2*r.consume.toNat + 4*writeTag r.write + 16*tag r.emit

def decode (v : Nat) : Result :=
  ⟨v % 2 == 1, (v/2) % 2 == 1,
    match v/4%4 with
    | 0 => none
    | j+1 => some (untag j),
    untag (v/16)⟩

theorem tag_lt (x) : tag x < 3 := by
  rcases x with _ | (_|_) <;> decide

theorem untag_tag (x) : untag (tag x) = x := by
  rcases x with _ | (_|_) <;> rfl

theorem complete (r : Result) : encode r < 48 ∧ decode (encode r) = r := by
  rcases r with ⟨(_|_),(_|_),(_|(_|(_|_))),(_|(_|_))⟩ <;> exact ⟨by decide,rfl⟩

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + 64 * pack (fun j => f (j+1)) n

theorem pack_lt (f : Nat → Nat) (h : ∀ j, f j < 64) (n : Nat) :
    pack f n < 64^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (fun j => f (j+1)) fun j => h (j+1)
    rw [pack, pow_succ]
    have := h 0
    omega

theorem digit (f : Nat → Nat) (h : ∀ j, f j < 64) (n i : Nat) (hi : i < n) :
    pack f n / 64^i % 64 = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, pack,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (h 0), zero_add]
      exact ih (fun j => f (j+1)) (fun j => h (j+1)) j (by omega)

def row (f : CoinLoader.Gates.Op) (a : Bool) (i : Nat) :=
  encode (f a (untag (i / 3)) (untag (i % 3)))

theorem row_lt (f a i) : row f a i < 64 := (complete _).1.trans (by decide)

theorem table_lt (f a) : pack (row f a) 9 < 2^54 :=
  (pack_lt _ (row_lt f a) _).trans_le (by decide)

def packet (f : CoinLoader.Gates.Op) (a : Bool) (x y : Option Bool) : Packet :=
  ⟨a.toNat, tag x, tag y, pack (row f false) 9, pack (row f true) 9⟩

theorem valid (f a x y) : (packet f a x y).Valid :=
  ⟨by change a.toNat < 2; cases a <;> decide, tag_lt _, tag_lt _, table_lt _ _, table_lt _ _⟩

theorem answer (p : Packet) (h : p.Valid) :
    p.answer = (if p.acc = 0 then p.lower else p.upper) / 64^(p.sym * 3 + p.cell) % 64 := by
  rcases h with ⟨ha,hx,hy,hl,hu⟩
  let j := p.sym * 3 + p.cell
  have hj : j < 2^32 := by unfold j; omega
  have hk : j*6 < 2^32 := by unfold j; omega
  have hi : j*6 ≤ 64 := by unfold j; omega
  have hp : (2:Nat)^(j*6) = 64^j := by rw [Nat.mul_comm j, pow_mul,show (2:Nat)^6 = 64 by decide]
  have mask (n : Nat) : (n &&& 63) % 2^64 = n%64 := by
    rw [show n &&& 63 = n%64 from Nat.and_two_pow_sub_one_eq_mod n 6,
      Nat.mod_eq_of_lt (by omega)]
  let t := if p.acc = 0 then p.lower else p.upper
  have ht : t < 2^64 := by unfold t; split <;> omega
  have hs : AluOp.apply .selp [p.lower,p.upper,AluOp.apply (.setp .eq 32 false) [p.acc,0]] = t := by
    unfold t
    rcases (show p.acc = 0 ∨ p.acc = 1 by omega) with h|h <;> rw [h] <;> rfl
  unfold Packet.answer alu
  dsimp only
  rw [hs]
  simp only [AluOp.apply, Bool.false_eq_true, ↓reduceIte]
  change (((t % 2^64) >>> Nat.min ((((j % 2^32) * 6) % 2^32) % 2^32) 64) &&& 63) % 2^64 =
    t / 64^j % 64
  rw [mask,Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hk,show Nat.min (j*6) 64 = j*6 from Nat.min_eq_left hi,
    Nat.shiftRight_eq_div_pow,hp]

theorem packet_answer (f a x y) :
    (packet f a x y).answer = encode (f a x y) := by
  rw [answer _ (valid f a x y)]
  have hj : tag x * 3 + tag y < 9 := by have := tag_lt x; have := tag_lt y; omega
  have ht : (if a.toNat = 0 then pack (row f false) 9 else pack (row f true) 9) =
      pack (row f a) 9 := by cases a <;> rfl
  change (if a.toNat = 0 then pack (row f false) 9 else pack (row f true) 9) /
    64^(tag x * 3 + tag y) % 64 = _
  rw [ht,digit _ (row_lt f a) _ _ hj]
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> rfl

theorem transition (f a x y) : decode (packet f a x y).answer = f a x y := by
  rw [packet_answer]
  exact (complete _).2

#print axioms complete
#print axioms packet_answer
#print axioms transition

end VerifiedGate
