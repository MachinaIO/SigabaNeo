import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Decision

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Sum
variable {C : Context} {r : C.Input} (p : Decide.Plan)

/-- Read the saved comparison and accumulator as little-endian words. -/
def natural (x : Ram C) (b n : ℕ) :=
  ofWord (Word.collectBlocks (fun i ↦ x.raw 3 (b+4*i) 4) n)

@[simp] theorem natural_eq (x : Ram C) (b n : ℕ) (r : C.Input) :
    (natural x b n).read r = Sample.natural (x.read r) b n := by
  have h : (Word.collectBlocks (fun i ↦ x.raw 3 (b+4*i) 4) n).bits r =
      BitVec.ofNat (32*n) (Sample.natural (x.read r) b n) := by
    apply block_ext (w:=32) (n:=n)
    intro i hi
    apply BitVec.eq_of_toNat_eq
    have lt : (x.read r).array 3 b 4 i < 2^32 := Bank.word_lt ..
    rw [Word.blockAt_collect _ _ _ hi,Ram.raw_eq,blockAt_toNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Sample.natural_lt ..),Sample.natural,pack_get,List.getD,
      List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
      Nat.mod_eq_of_lt lt]
    rfl
  rw [natural,read_ofWord,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Sample.natural_lt ..)]

def parts (x : Ram C) (j i : ℕ) := Totals.pair x (Sum.location p.s (p.s.tiles*j+i))
def lane (x : Ram C) (j i : ℕ) :=
  IntWire.sumRange (fun k ↦ parts p x j (i+256*k)) 0 (Decide.reads p.s.tiles i)

theorem lane_eq (x : Ram C) (j : ℕ) (r : C.Input) :
    Reduce.reads (lane p x j) r =
      Decide.subtotal p.s.tiles ((Sample.inputs p (x.read r)).parts j) := by
  funext i
  let f := (Sample.inputs p (x.read r)).parts j
  have e := IntWire.read_sumRange (fun k ↦ parts p x j (i+256*k)) r
    (fun n ↦ ∑ k ∈ Finset.range n, f (i+256*k))
    (by intro k; rw [Finset.sum_range_succ,parts,Totals.pair_eq]; rfl)
    0 (Decide.reads p.s.tiles i)
  simpa only [Finset.range_zero,Finset.sum_empty,zero_add,Nat.zero_add,
    Reduce.reads,lane,Decide.subtotal,f] using e

def addPlane (j : ℕ) (x : NatWire C) (y : IntWire C) :=
  let delta := (Reduce.transfer y).scale (2^(p.mode.shift p.s.scale j))
  ((IntWire.lift x).add delta).unsigned 352

theorem addPlane_eq (j : ℕ) (x : NatWire C) (y : IntWire C) (r : C.Input) :
    (addPlane p j x y).read r = p.mode.update p.s.scale j (x.read r) (y.read r) := by
  have h : Reduction.transfer (y.read r) = Decide.signed128 (y.read r) := by
    rw [Reduction.transfer,Int.bmod_def,Decide.signed128]
    split <;> omega
  rw [addPlane,IntWire.read_unsigned,IntWire.read_add,IntWire.read_lift,IntWire.read_scale,
    Reduce.transfer_eq,h,Int.natCast_pow,Int.cast_ofNat_Int,Decide.Mode.update_eq]

def series (x : Ram C) : ℕ → NatWire C
  | 0 => if p.mode = .first then lit 0 else natural x p.baseSum 11
  | j+1 => addPlane p j (series x j) (Reduce.sum (lane p x j))

theorem series_eq (x : Ram C) (n : ℕ) (r : C.Input) :
    (series p x n).read r = p.context.total p.s (Sample.inputs p (x.read r)).parts
      (p.seed (Sample.inputs p (x.read r))) n := by
  induction n with
  | zero =>
    rw [series,Decide.Context.total,Decide.Plan.seed]
    cases p.mode <;> simp [Decide.Mode.atSite,Sample.inputs]
  | succ j ih =>
    rw [series,addPlane_eq,ih,Reduce.sum_eq,lane_eq,Decide.Context.total]
    rfl

def total (x : Ram C) := (series p x p.count).low 352

theorem total_eq (x : Ram C) (r : C.Input) :
    ((total p x).bits r).toNat = p.total (Sample.inputs p (x.read r)) := by
  rw [total,bits_low,BitVec.toNat_ofNat,series_eq]
  exact Nat.mod_eq_of_lt (p.total_lt _)

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
