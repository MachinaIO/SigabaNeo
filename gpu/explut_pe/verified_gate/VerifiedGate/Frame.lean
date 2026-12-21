import VerifiedGate.Encoding

/-! A concrete array interpreter for fixed-address packed gate streams. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates
open Turing
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- A serialized instruction contains no runtime input or coins. -/
structure Image where
  index : Nat
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

variable {n : Nat}

def compileGate (g : Gate n) : Image :=
  ⟨g.address.val,pack (row g.op false) 9,pack (row g.op true) 9⟩

/-- Mutable cells, a read-only input cursor, a bit and an output stack.
The first n coin cells suffice because every gate has a Fin n address. -/
structure Frame where
  cells : Array (Option Bool)
  cursor : Nat := 0
  acc : Bool := false
  stack : List Bool := []
  deriving Repr, DecidableEq

def start (n : Nat) (coins : List Bool) : Frame :=
  { cells := Array.ofFn fun i : Fin n => coins[i.val]? }

def makePacket (xs : Array Bool) (s : Frame) (g : Image) : Packet :=
  ⟨s.acc.toNat, tag xs[s.cursor]?, tag (s.cells.getD g.index none), g.lower,g.upper⟩

def advance (s : Frame) (i : Nat) (r : Result) : Frame :=
  { cells := match r.write with
    | none => s.cells
    | some y => s.cells.setIfInBounds i y
    cursor := s.cursor + r.consume.toNat
    acc := r.acc
    stack := match r.emit with
    | none => s.stack
    | some y => y :: s.stack }

def step (xs : Array Bool) (s : Frame) (g : Image) : Frame :=
  advance s g.index (decode (makePacket xs s g).answer)

def startStore (coins : List Bool) : Store := { mem := tapeOfList coins }

structure Related (n : Nat) (s : Frame) (t : Store) : Prop where
  size : s.cells.size = n
  read : ∀ i < n, s.cells[i]? = some (t.mem i)
  cursor : s.cursor = t.cursor
  acc : s.acc = t.acc
  emitted : s.stack.reverse = t.out

theorem init_related (n : Nat) (coins : List Bool) :
    Related n (start n coins) (startStore coins) := by
  refine ⟨Array.size_ofFn,?_,rfl,rfl,rfl⟩
  intro i hi
  simp [start,hi,startStore]

theorem packet_valid (xs : Array Bool) (s : Frame) (g : Gate n) :
    (makePacket xs s (compileGate g)).Valid :=
  valid g.op _ _ _

variable {s : Frame} {t : Store}

theorem packet_eq (h : Related n s t) (x : List Bool) (g : Gate n) :
    makePacket x.toArray s (compileGate g) =
      packet g.op t.acc x[t.cursor]? (t.mem g.address.val) := by
  simp [makePacket,compileGate,packet,h.acc,h.cursor,Array.getD_eq_getD_getElem?,
    h.read g.address.val g.address.isLt]

theorem advance_related (h : Related n s t) (i : Fin n) (r : Result) :
    Related n (advance s i.val r) (update t i.val r) := by
  refine ⟨?_,?_,congrArg (· + r.consume.toNat) h.cursor,rfl,?_⟩
  · cases hw : r.write <;> simp [advance,hw,h.size]
  · intro j hj
    cases hw : r.write with
    | none => simpa only [advance,update,hw] using h.read j hj
    | some z =>
      simp only [advance,update,hw,Array.getElem?_setIfInBounds,h.size,
        ite_eq_left i.isLt,h.read j hj]
      by_cases he : i.val = j
      · subst j
        simp
      · simp [he, Function.update_of_ne (show (j : Int) ≠ i.val by omega)]
  · cases he : r.emit <;> simp [advance,update,he,h.emitted]

theorem step_related (h : Related n s t) (x : List Bool) (g : Gate n) :
    Related n (step x.toArray s (compileGate g)) (evalGate x t g) := by
  rw [step,packet_eq h,transition]
  exact advance_related h g.address _

theorem fold_related (x : List Bool) (gs : List (Gate n)) (h : Related n s t) :
    Related n ((gs.map compileGate).foldl (step x.toArray) s)
      (gs.foldl (evalGate x) t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih => exact ih (step_related h x g)

def interpret (n : Nat) (gs : List Image) (x coins : List Bool) : List Bool :=
  (gs.foldl (step x.toArray) (start n coins)).stack.reverse

theorem interpret_eq (gs : List (Gate n)) (x coins : List Bool) :
    interpret n (gs.map compileGate) x coins = eval x gs coins :=
  (fold_related x gs (init_related n coins)).emitted

#print axioms interpret_eq

end VerifiedGate
