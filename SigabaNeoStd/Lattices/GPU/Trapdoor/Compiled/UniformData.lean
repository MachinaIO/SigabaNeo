import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformScan

/-!
# Memory layout of uniform_kernel at any supported digit count

Each 64-thread block produces 256 coefficients. A lane issues either
four main-prime writes or four pairs of writes to the two secret limbs.
The other key fields remain unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

/-- Specialize the addresses of the first secret limb, the other limb
and the failure flag. All register assignments and jump targets come
from the decoded CUDA entry. -/
private def specialize (w : ℕ) : PInstr → PInstr
  | (g,.alu (.add 64) d [.reg a,.imm k]) =>
    (g,.alu (.add 64) d [.reg a,.imm
      (if k = 749632 then 4*secretLo w
       else if k = 43159624 then 4*flagIndex w else k)])
  | (g,.st .weak (.sp .global) 4 (.disp 21 64 (.ofNat k)) vs) =>
    (g,.st .weak (.sp .global) 4 (.disp 21 64
      (.ofNat (if 17268736 ≤ k then 557056*w+(k-17268736) else k))) vs)
  | i => i

def kernel (w : ℕ) : KDecoded :=
  { uniform_kernel with body := uniform_kernel.body.map (specialize w) }

theorem binary : kernel 31 = uniform_kernel := by rfl

def left (f : Tape) (i : ℕ) := Layout.uniform 2013265921 5 (Tape.window f (5*i) 5)
def secret (f : Tape) (i : ℕ) := Layout.uniform 5 3 (Tape.window f (696320+3*i) 3)

def values (w : ℕ) (f : Tape) (idx : ℕ) : ℕ :=
  if idx < secretLo w then (result (left f (idx-16400))).val
  else if idx < secretHi w then short 2013265921 (result (secret f (idx-(secretLo w))))
  else short 1811939329 (result (secret f (idx-(secretHi w))))

abbrev status (w : ℕ) (key : Buffer) := key.maximum 4 (flagIndex w) (.inl rfl)

def leftField (key : Buffer) (i : ℕ) := key.field 4 (16400+i)
def secretField (w : ℕ) (key : Buffer) (i : ℕ) (l : Loc) :=
  key.field 4 (secretLo w+i) l ∨ key.field 4 (secretHi w+i) l

def four (f : ℕ → WriteSet) (i : ℕ) (l : Loc) :=
  f i l ∨ f (i+1) l ∨ f (i+2) l ∨ f (i+3) l

def contribution (f : ℕ → ℕ) (i : ℕ) := max (f i) (max (f (i+1)) (max (f (i+2)) (f (i+3))))

def damage (f : Tape) (i : ℕ) :=
  if i < 139264 then contribution (fun j => missing (left f j)) i
  else contribution (fun j => missing (secret f j)) (i-139264)

def payload (w : ℕ) (key : Buffer) (i : ℕ) :=
  if i < 139264 then four (leftField key) i else four (secretField w key) (i-139264)

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

def launch (w : ℕ) (key coins : Buffer) (heap : List Alloc) :=
  shape 64 (uniformBlocks w) 1 1 [key.addr,coins.addr] heap

abbrev machine (w : ℕ) (key coins : Buffer) (heap : List Alloc) := (launch w key coins heap).prog (kernel w)
abbrev Id (w : ℕ) := Lanes 64 (uniformBlocks w) 1 1

def first (t : Id w) := (t.1.val*64+t.2.val)*4

structure Input (w : ℕ) (key coins : Buffer) (heap : List Alloc) (f : Tape) : Prop where
  width : w ≤ 60
  admit : (launch w key coins heap).Admits (kernel w)
  source : coins.Fits heap (8*(Layout.keyWords w))
  target : key.Fits heap ((4*flagIndex w)+4)
  apart : coins.slot ≠ key.slot
  zero : key.initialized (machine w key coins heap).init 4 (flagIndex w) 0
  words : ∀ i < Layout.keyWords w, coins.initialized (machine w key coins heap).init 8 i (f i).val

structure Ready (w : ℕ) (P : Machine T) (t : T) (key coins : Buffer) (f : Tape) : Prop where
  width : w ≤ 60
  code : (P.env t).code = (kernel w).body
  win : (P.env t).window = 0
  ptr : (P.env t).bytes (.sp .global) 4 4 (addPtr key.addr (4*flagIndex w)).toNat =
    some (status w key).locs
  load : ∀ i < Layout.keyWords w, Load (P.env t) key.outside P.init (.sp .global) 8
    (addPtr coins.addr (8*i)).toNat (coin (f i)).toNat
  store : ∀ i < flagIndex w, Store (P.env t) (key.image 4 (values w f)) (.sp .global)
    4 (addPtr key.addr (4*i)).toNat (values w f i) (key.field 4 i)

theorem prepare (h : Input w key coins heap f) (t : Id w) :
    Ready w (machine w key coins heap) t key coins f := by
  refine ⟨h.width,rfl,Compiled.window (args := [key.addr,coins.addr]) (heap := heap) (kernel w) t,
    ?_,?_,?_⟩
  · have e := Buffer.address (i := flagIndex w) (w := 4) h.target h.admit rfl (.inl rfl) (by omega) t
    exact Buffer.atomicAddress e
  · intro j hj
    rw [coin_val]
    exact Buffer.load h.source h.admit rfl (.inr rfl) (by omega) t
      (fun _ e => Buffer.disjoint h.apart e) (h.words _ hj)
  · intro j hj
    exact Buffer.store h.target h.admit rfl (.inl rfl) (by omega) t (values w f)

theorem plus (a i j : ℕ) : off (addPtr a i) j = addPtr a (i+j) := by
  rw [off_eq,addPtr,addPtr,← UInt64.ofNat_add,← UInt64.ofNat_add,← UInt64.ofNat_add,Nat.add_assoc]

theorem Ready.read (h : Ready w P t key coins f) {b k j a d : ℕ} (hj : j < k)
    (lt : b+k ≤ Layout.keyWords w) (ho : a+d = 8*(b+j)) :
    Load (P.env t) key.outside P.init (.sp .global) 8
      (off (addPtr coins.addr a) d).toNat (coin (Tape.window f b k ⟨j,hj⟩)).toNat := by
  rw [plus,ho]
  exact h.load _ (by omega)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
