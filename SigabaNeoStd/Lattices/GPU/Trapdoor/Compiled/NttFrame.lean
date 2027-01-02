import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttMemory

/-! # Register cuts at the three strided loops and the CTA barriers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


def test (w : ℕ) := bit (Cmp.eq.on 32 true w 4)
def outside (i n : ℕ) := geU 32 i n
def indexOf (i : ℕ) (a : ℕ) := i*256+a

namespace Frame

variable (b : Plan) (d : Job) (t : b.Lanes)

def basic : Bindings :=
  [(3,256),(4,b.inv.toNat),(6,b.n),(10,b.number t.1),(15,(b.limb t.1).dst),
   (16,b.stride),(17,b.w),(18,b.w),(19,d.p),(22,b.twBase t.1+1536),
   (24,b.table t.1),(26,b.table t.1+8*b.n),(27,t.2),(28,outside t.2 b.n)]

def head := point 26 ((14,b.recBase t.1+768)::basic b d t)
def opened := point 145 (basic b d t)
def copying : Bindings := (31,b.dst t.1)::(32,256)::(14,b.recBase t.1+768)::basic b d t
def invCopy (i : ℕ) := point 33 ((33,i)::copying b d t)
def fwdCopy (i : ℕ) := point 63 ((51,i)::(50,narrow d.p)::copying b d t)
def copy (i : ℕ) := if i < b.n then
    if b.inv then invCopy b d t i else fwdCopy b d t i
  else opened b d t

def ladder (a : ℕ) : Bindings :=
  (114,b.n/2)::(115,a)::(117,b.dst t.1)::(118,narrow d.p)::(119,256)::basic b d t

def endSteps := point 370 (basic b d t)
def barrier (a : ℕ) := point 153 (ladder b d t a)
def beginStep (a : ℕ) := point 154 (ladder b d t a)
def endStep (a : ℕ) := point 367 (ladder b d t a)
def around (a : ℕ) := if a < b.n then barrier b d t a else endSteps b d t

def common (a : ℕ) : Bindings :=
  (121,half b.n b.inv a)::(125,b.n/half b.n b.inv a)::ladder b d t a

def invPass (a i : ℕ) := point 165 ((126,i)::common b d t a)
def fwdPass (a i : ℕ) := point 267 ((196,i)::common b d t a)
def pass (a i : ℕ) := if i < b.n/2 then
    if b.inv then invPass b d t a i else fwdPass b d t a i
  else endStep b d t a

def lastBarrier := point 372 (basic b d t)
def beginLast := point 373 (basic b d t)
def scaling : Bindings :=
  [(6,b.n),(17,b.w),(18,b.w),(19,d.p),(22,b.twBase t.1+1536),(24,b.table t.1),
   (26,b.table t.1+8*b.n),(269,b.dst t.1),(270,narrow d.p),(271,256)]
def scale (i : ℕ) := point 378 ((27,i)::scaling b d t)
def last (i : ℕ) := if i < b.n then scale b d t i else point 506 []

end Frame

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem taken_test (h : b.Valid) : taken (test b.w) = decide (b.w=4) :=
  eq32_iff h.w32 (by decide)

theorem test_eq (h : b.Valid) : test b.w = bit (decide (b.w=4)) := by
  have e := taken_test h
  unfold test at e
  rw [taken_bit] at e
  exact congrArg bit e

theorem outside_eq (hi : i < 2^32) (hj : j < 2^32) :
    taken (outside i j) = decide (j ≤ i) := by rw [outside,geU_eq hi hj,taken_bit]

theorem zero_inv (b : Plan) :
    taken (bit (Cmp.eq.on 16 true b.inv.toNat 0)) = !b.inv := by cases b.inv <;> rfl

theorem nonzero_inv (b : Plan) :
    taken (bit (Cmp.ne.on 16 true b.inv.toNat 0)) = b.inv := by cases b.inv <;> rfl

theorem dst_eq (u : Setup b d heap c) :
    (b.stride*b.number c%2^64+(b.limb c).dst)%2^64 = b.dst c := by
  rw [Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt (u.args.dst_lt u.valid u.placed)

theorem loadEq {w p q x : ℕ} {sp : Win} (u : Load e R M sp b.w q x)
    (width : b.w = w) (ptr : p = q) : Load e R M sp w p x := by rwa [width,← ptr] at u

theorem storeEq {w p q x : ℕ} {sp : Win} (u : Store e M sp b.w q x R)
    (width : b.w = w) (ptr : p = q) : Store e M sp w p x R := by rwa [width,← ptr] at u

theorem byParam {w p q x : ℕ} (a : Param e M w q x)
    (ok : ∀ l, Word.Param l → R l) (ptr : p = q) : Load e R M (.sp .param) w p x := by
  rw [ptr]
  exact Word.load_param a ok []

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
