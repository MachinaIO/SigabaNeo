import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RegisterWords

/-!
# Carry propagation through the two halves of the saved image
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Straight

def extra : Form → ℕ
  | .regular => 0
  | _ => 1

def pairStart (f : Form) := 61 + extra f
def storeAt (f : Form) := 72 + extra f
def pairPtr (f : Form) := 63 + extra f
def loReg (f : Form) := 64 + extra f
def hiReg (f : Form) := 69 + extra f

def beforeAdd (f : Form) (a b : Values) (block i : ℕ) (p : UInt64) (v : ℤ) : SymRegs :=
  (61,u (lo v))::(60,u (hi v))::(35,u (hi (a i)))::(pairPtr f,p)::
    Refill.list (firstFrame f a b block) i

def merged (f : Form) (a b : Values) (block i : ℕ) (p : UInt64) (v : ℤ) : SymRegs :=
  (loReg f,u (lo (a i + v)))::(hiReg f,u (hi (a i + v)))::(pairPtr f,p)::
    Refill.list (firstFrame f a b block) i

private def inputs (x y : ℤ) : File ℕ :=
  [(61,lo y),(60,hi y),(34,lo x),(35,hi x)]

private def outputs (f : Form) (x y : ℤ) : File ℕ :=
  [(loReg f,(AluOp.cvt 64 128 false).apply [bottom x y]),
   (hiReg f,(AluOp.cvt 64 128 false).apply [top x y])]

theorem sumCode (f : Form) (base w : ℕ) (x y : ℤ) :
    Forward (program f base w).body (pairStart f) (storeAt f)
      (fun k => decide (loReg f ≤ k)) (inputs x y) (outputs f x y) := by
  cases f <;> exact ⟨rfl,rfl,trivial⟩

variable {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem} {R : WriteSet}
    {f : Form} {base w : ℕ} {a b : Values} {block i : ℕ} {p : UInt64} {v : ℤ}

theorem add (hc : (P.env t).code = (program f base w).body)
    (h : Abs s (pairStart f) (beforeAdd f a b block i p v)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (storeAt f) (merged f a b block i p v) := by
  have read := h.2.2
  have known : Known s 0 (inputs (a i) v) :=
    ⟨(read 61 _ rfl).trans (congrArg some (word_lo v)),
     (read 60 _ rfl).trans (congrArg some (word_hi v)),
     (read 34 (u (lo (a i))) (by cases f <;> rfl)).trans (congrArg some (word_lo _)),
     (read 35 _ rfl).trans (congrArg some (word_hi (a i))),trivial⟩
  obtain ⟨z,path,safe,loc,out,keep⟩ := (sumCode f base w (a i) v).run
    (R := R) (M := M) (N := N) hc h.1 h.2.1 known
  have same (r : ℕ) (x : UInt64) (hp : decide (loReg f ≤ r) = false)
      (hr : look (beforeAdd f a b block i p v) r = some x) :
      z.regs r = some x.toNat := (keep r hp).trans (read r x hr)
  have e := addWords (a i) v
  have l : z.regs (loReg f) = some (u (lo (a i+v))).toNat := by
    rw [word_lo,← e.1,← Nat.zero_add (loReg f)]
    exact out.1
  have u' : z.regs (hiReg f) = some (u (hi (a i+v))).toNat := by
    rw [word_hi,← e.2,← Nat.zero_add (hiReg f)]
    exact out.2.1
  refine ⟨z,path,knownAbs safe loc ?_⟩
  cases f
  · exact ⟨l,u',same 63 _ rfl rfl,same 8 _ rfl rfl,same 1 _ rfl rfl,same 2 _ rfl rfl,
      same 34 _ rfl rfl,same 56 _ rfl rfl,trivial⟩
  all_goals
    exact ⟨l,u',same 64 _ rfl rfl,same 8 _ rfl rfl,same 1 _ rfl rfl,same 2 _ rfl rfl,
      same 34 _ rfl rfl,same 56 _ rfl rfl,same 62 _ rfl rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
