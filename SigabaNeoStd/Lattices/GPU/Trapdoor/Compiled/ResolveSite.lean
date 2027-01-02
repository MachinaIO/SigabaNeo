import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Depot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffGadget
import SigabaNeoStd.GPU.PTX.Block.Saved
import SigabaNeoStd.GPU.PTX.Block.Integer
import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite

/-! # The two copies of the exact comparison in the runtime module -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


/-- Program and register offsets refer to the beginning of the shared
arithmetic sequence. The gadget caller also uses the carry flag. -/
inductive Site where
  | white | gadget

namespace Site

def kernel : Site → KDecoded
  | .white => white_kernel
  | .gadget => gadget_kernel

def frame (a : Site) : Depot.Frame :=
  ⟨"__local_depot11",match a with | .white => 1048576 | .gadget => 2097152,44⟩

def pc (a : Site) (i : ℕ) := match a with | .white => i | .gadget => i+623
def r (a : Site) (i : ℕ) := match a with | .white => i | .gadget => i+525
def stop (a : Site) (i : ℕ) := match a with | .white => i | .gadget => i+625

def gate : Site → Lex.Site
  | .white => Lex.whiteStart
  | .gadget => Lex.gadgetStart

def divide : Site → Lex.Site
  | .white => Lex.whiteDivide
  | .gadget => Lex.gadgetDivide

def coin : Site → Lex.Site
  | .white => Lex.whiteCoin
  | .gadget => Lex.gadgetCoin

def call : Site → Cutoff.Call
  | .white => Cutoff.whiteCall
  | .gadget => Cutoff.gadgetCall

theorem gate_code (a : Site) : Lex.Gate a.gate a.kernel.body := by
  cases a
  · exact Lex.whiteStart_code
  · exact Lex.gadgetStart_code

theorem divide_code (a : Site) : Lex.Divide a.divide a.kernel.body (a.pc 1066) := by
  cases a
  · exact Lex.whiteDivide_code
  · exact Lex.gadgetDivide_code

theorem coin_code (a : Site) : Lex.Order a.coin a.kernel.body 1 0 := by
  cases a
  · exact Lex.whiteCoin_code
  · exact Lex.gadgetCoin_code

theorem call_code (a : Site) : a.call.Listing a.kernel.body := by
  cases a
  · exact Cutoff.white_call
  · exact Cutoff.gadget_call

theorem address (a : Site) (dyn c t : ℕ) (al i : ℕ) (hi : i < 4*a.frame.words)
    (ha : 4%al = 0) (hu : i%al = 0) :
    (a.kernel.vars dyn).locate c t .local al (a.frame.base+i) =
      some (.byte a.frame.name (some (c,some t)) i) := by
  have vs : (a.kernel.vars dyn).vars.filter (·.space == .local) =
      [⟨a.frame.name,.local,a.frame.base,176,4,[]⟩] := by cases a <;> rfl
  change i < 176 at hi
  simp [Vars.locate,vs,ha,hu,hi]

end Site

abbrev Threads := Depot.Threads

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

structure Ready (a : Site) (P : Machine (Threads n m)) (t : Threads n m) : Prop where
  code : (P.env t).code = a.kernel.body
  mem : a.frame.In (P.env t) t

theorem ready (a : Site) (ℓ : KLaunch) (t : Threads ℓ.nctas ℓ.nthreads) :
    Ready a (ℓ.prog a.kernel) t :=
  ⟨rfl,by
    constructor
    · cases a <;> decide
    · exact a.address ℓ.dyn t.1 t.2⟩

abbrev writes (a : Site) (t : Threads n m) (k len : ℕ) := Depot.region a.frame t k len
abbrev cell (a : Site) (t : Threads n m) (k : ℕ) := Depot.field a.frame t k
abbrev has (a : Site) (t : Threads n m) (k len x : ℕ) (M : Mem) :=
  Depot.Holds a.frame t k len x M

def atWord (a : Site) (i : ℕ) := a.frame.base+4*i

theorem dispField (a : Site) (hi : i+j ≤ 44) :
    ofInt 64 ((atWord a i : ℤ) + ↑(4*j : ℕ)) = atWord a i+4*j := by
  unfold ofInt atWord
  have : a.frame.base < 3000000 := by cases a <;> decide
  omega

theorem Ready.put (u : Ready a P t) (out : has a t i k x N)
    (endAt : i+k ≤ 44) (inside : j < k) (eq : y = Fixed.word x j) :
    Store (P.env t) N (.sp .local) 4 (ofInt 64 ((atWord a i : ℤ) + ↑(4*j : ℕ))) y
      (cell a t (i+j)) := by
  rw [dispField _ (by omega)]
  exact out.store u.mem endAt inside (by rw [eq,Nat.mod_eq_of_lt (Fixed.word_lt ..)])

theorem Ready.get (u : Ready a P t) (input : has a t i k x M)
    (endAt : i+k ≤ 44) (inside : j < k) :
    Load (P.env t) (writes a t i k) M (.sp .local) 4
      (ofInt 64 ((atWord a i : ℤ) + ↑(4*j : ℕ))) (Fixed.word x j) := by
  rw [dispField _ (by omega)]
  exact input.load u.mem endAt (fun _ => id) inside

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
