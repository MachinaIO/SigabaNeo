import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformScan

/-!
# Memory layout of uniform_kernel for base 2 and 31 digits

Each 64-thread block produces 256 coefficients. A lane issues either
four main-prime writes or four pairs of writes to the two secret limbs.
The other key fields remain unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream


def left (f : Tape) (i : ℕ) := Layout.uniform 2013265921 5 (Tape.window f (5*i) 5)
def secret (f : Tape) (i : ℕ) := Layout.uniform 5 3 (Tape.window f (696320+3*i) 3)

def values (f : Tape) (idx : ℕ) : ℕ :=
  if idx < 187408 then (result (left f (idx-16400))).val
  else if idx < 4504592 then short 2013265921 (result (secret f (idx-187408)))
  else short 1811939329 (result (secret f (idx-4504592)))

abbrev status (key : Buffer) := key.maximum 4 10789906 (.inl rfl)

def leftField (key : Buffer) (i : ℕ) := key.field 4 (16400+i)
def secretField (key : Buffer) (i : ℕ) (l : Loc) :=
  key.field 4 (187408+i) l ∨ key.field 4 (4504592+i) l

def four (f : ℕ → WriteSet) (i : ℕ) (l : Loc) :=
  f i l ∨ f (i+1) l ∨ f (i+2) l ∨ f (i+3) l

def contribution (f : ℕ → ℕ) (i : ℕ) := max (f i) (max (f (i+1)) (max (f (i+2)) (f (i+3))))

def damage (f : Tape) (i : ℕ) :=
  if i < 139264 then contribution (fun j => missing (left f j)) i
  else contribution (fun j => missing (secret f j)) (i-139264)

def payload (key : Buffer) (i : ℕ) :=
  if i < 139264 then four (leftField key) i else four (secretField key) (i-139264)

variable {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

def launch (key coins : Buffer) (heap : List Alloc) :=
  shape 64 17408 1 1 [key.addr,coins.addr] heap

abbrev machine (key coins : Buffer) (heap : List Alloc) := (launch key coins heap).prog uniform_kernel
abbrev Id := Lanes 64 17408 1 1

def first (t : Id) := (t.1.val*64+t.2.val)*4

structure Input (key coins : Buffer) (heap : List Alloc) (f : Tape) : Prop where
  admit : (launch key coins heap).Admits uniform_kernel
  source : coins.Fits heap (8*13647872)
  target : key.Fits heap (43159624+4)
  apart : coins.slot ≠ key.slot
  zero : key.initialized (machine key coins heap).init 4 10789906 0
  words : ∀ i < 13647872, coins.initialized (machine key coins heap).init 8 i (f i).val

structure Ready (P : Machine T) (t : T) (key coins : Buffer) (f : Tape) : Prop where
  code : (P.env t).code = uniform_kernel.body
  win : (P.env t).window = 0
  ptr : (P.env t).bytes (.sp .global) 4 4 (addPtr key.addr 43159624).toNat =
    some (status key).locs
  load : ∀ i < 13647872, Load (P.env t) key.outside P.init (.sp .global) 8
    (addPtr coins.addr (8*i)).toNat (coin (f i)).toNat
  store : ∀ i < 10789906, Store (P.env t) (key.image 4 (values f)) (.sp .global)
    4 (addPtr key.addr (4*i)).toNat (values f i) (key.field 4 i)

theorem prepare (h : Input key coins heap f) (t : Id) :
    Ready (machine key coins heap) t key coins f := by
  refine ⟨rfl,Compiled.window (args := [key.addr,coins.addr]) (heap := heap) uniform_kernel t,
    ?_,?_,?_⟩
  · have e := Buffer.address (i := 10789906) (w := 4) h.target h.admit rfl (.inl rfl) (by decide) t
    exact Buffer.atomicAddress e
  · intro j hj
    rw [coin_val]
    exact Buffer.load h.source h.admit rfl (.inr rfl) (by omega) t
      (fun _ e => Buffer.disjoint h.apart e) (h.words _ hj)
  · intro j hj
    exact Buffer.store h.target h.admit rfl (.inl rfl) (by omega) t (values f)

theorem plus (a i j : ℕ) : off (addPtr a i) j = addPtr a (i+j) := by
  rw [off_eq,addPtr,addPtr,← UInt64.ofNat_add,← UInt64.ofNat_add,← UInt64.ofNat_add,Nat.add_assoc]

theorem Ready.read (h : Ready P t key coins f) {b k j a d : ℕ} (hj : j < k)
    (lt : b+k ≤ 13647872) (ho : a+d = 8*(b+j)) :
    Load (P.env t) key.outside P.init (.sp .global) 8
      (off (addPtr coins.addr a) d).toNat (coin (Tape.window f b k ⟨j,hj⟩)).toNat := by
  rw [plus,ho]
  exact h.load _ (by omega)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
