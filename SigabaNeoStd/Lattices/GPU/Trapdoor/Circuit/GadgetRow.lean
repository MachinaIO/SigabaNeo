import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.GadgetColumn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Gadget

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget StreamDraw

variable {C : Context} {r : C.Input} {p : Plan} {k i : ℕ} {x : Ram C} {b : Bank}

def start (p : Plan) (t : Tape C) (k : ℕ) (x y : NatWire C) :=
  pack p ((Modular.subWord (2^64) p.prime x y).low 64)
    (.constant _ 0) (.constant _ 0) (Word.collectBlocks (fun _ ↦ Word.constant 64 0) p.digits)
    (Word.collectBlocks (fun j ↦ t (p.localWord k j)) p.limit)

theorem start_eq (p : Plan) (t : Tape C) (k : ℕ) (x y : NatWire C) (r : C.Input) :
    (start p t k x y).bits r =
      state (p.initial k (x.read r) (y.read r)) 0 (fun _ ↦ 0) (t.read r) := by
  have ew := collect_eq (n:=p.limit) (fun j ↦ t (p.localWord k j)) r
    (fun j ↦ BitVec.ofFin (t.read r (p.localWord k j))) (fun _ _ ↦ rfl)
  have ev := collect_eq (n:=p.digits) (fun _ ↦ Word.constant (C:=C) 64 0) r
    (fun _ ↦ BitVec.ofNat 64 0) (fun _ _ ↦ Word.bits_constant ..)
  simp only [start,pack,Word.bits_cat,bits_low,Modular.subWord_eq,Word.bits_constant,ew,ev]
  rfl

def sample (p : Plan) (t : Tape C) (k : ℕ) (x y : NatWire C) :=
  run p p.digits 0 (p.s.base*p.s.power p.md%p.prime) (start p t k x y)

theorem sample_eq (h : p.Valid) (t : Tape C) (hk : k < p.s.n) (x y : NatWire C) (r : C.Input) :
    (sample p t k x y).bits r = output p (p.sample (t.read r) k (x.read r) (y.read r)) := by
  have v := h.stage hk (x.read r) (y.read r)
  exact run_eq (n:=p.digits) (start_eq p t k x y r) (by decide) v.height (Nat.zero_add _) (fun _ ↦ v)

def row (p : Plan) (x : Ram C) (k : ℕ) :=
  let a := x.array 8 0 8 (p.slot k)
  let b := x.array 3 p.s.ap 8 (p.slot k)
  let flag := x.word 3 p.s.drawStatus 4
  Word.choose ((a.lt (lit p.prime)).and (flag.eq (lit 0)))
    (sample p (Tape.bank x) k a b) (blank p)

private theorem select (p : Plan) (a flag : ℕ) (z : Option (ℕ → ℕ)) :
    (if a < p.prime ∧ flag = 0 then output p z else output p none) =
      output p (if p.prime ≤ a then none else if flag = 0 then z else none) := by
  split_ifs <;> first | rfl | omega

theorem row_eq (h : p.Valid) (x : Ram C) (r : C.Input) (hk : k < p.s.n) :
    (row p x k).bits r = output p (p.row (Sample.gadgetData p.s (x.read r)) k) := by
  simp only [row,Word.bits_choose,Flag.test_and,test_lt,NatWire.test_eq,read_lit,
    sample_eq h _ hk,blank_eq,Ram.read_array,Ram.read_word,Tape.read_bank,
    Bool.and_eq_true,decide_eq_true_eq,Plan.row,Sample.gadgetData,Plan.outcome]
  exact select _ _ _ _

theorem digits_lt (h : p.Valid) (d : Data) (hk : k < p.s.n) (j : ℕ) :
    p.digitsOf d k j < 2^64 := by
  unfold Plan.digitsOf
  cases hr : p.row d k with
  | none => exact (by decide : 0 < 2^64)
  | some v =>
    rw [Plan.row,Plan.outcome] at hr
    split_ifs at hr
    exact result_lt (fun _ ↦ by decide) (Nat.zero_add _) (fun _ ↦ h.stage hk _ _) hr j

def item (p : Plan) (a : Output p C) (j : ℕ) :=
  ofWord (block 64 (Word.lower 1 (64*p.digits) a) j)

theorem item_eq {d : Data} {a : Output p C} (h : p.Valid) (hk : k < p.s.n)
    (ha : a.bits r = output p (p.row d k)) (hi : i < p.digits) :
    (item p a i).read r = p.digitsOf d k i := by
  have e := (Word.split_bits (m:=1) (n:=64*p.digits) ha).2
  exact Word.scalar (block_eq e _ hi) (digits_lt h d hk _)

def report (p : Plan) (x : Ram C) (z : ℕ → Output p C) (k : ℕ) :=
  let a := x.array 8 0 8 (p.slot k)
  let flag := x.word 3 p.s.drawStatus 4
  let err := mux (a.lt (lit p.prime)) (mux (flag.eq (lit 0)) (lit 1) flag) (lit 2)
  mux (Word.upper 1 (64*p.digits) (z k)).asFlag (lit 0) err

private theorem status (p : Plan) (ok : Bool) (a f : ℕ) :
    (if ok then 0 else if a < p.prime then (if f = 0 then 1 else f) else 2) =
    (if ok then 0 else if p.prime ≤ a then 2 else if f = 0 then 1 else f) := by
  split_ifs <;> first | rfl | omega

theorem report_eq {z : ℕ → Output p C} (hx : x.read r = b)
    (hz : (z k).bits r = output p (p.row (Sample.gadgetData p.s b) k)) :
    (report p x z k).read r = p.code (Sample.gadgetData p.s b) k := by
  have e := (Word.split_bits (m:=1) (n:=64*p.digits) hz).1
  rw [report,read_mux,Word.asFlag_eq e,read_lit,Plan.code]
  simp only [read_mux,test_lt,NatWire.test_eq,read_lit,Ram.read_array,Ram.read_word,hx,
    decide_eq_true_eq,Plan.error,Sample.gadgetData]
  exact status _ _ _ _

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
