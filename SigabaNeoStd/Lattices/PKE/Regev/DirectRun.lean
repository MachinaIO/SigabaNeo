import SigabaNeoStd.Lattices.PKE.Regev.Run
import SigabaNeoStd.Circuit.Direct.Terminal
import SigabaNeoStd.Circuit.Direct.Products

/-! Direct NAND controller for every Regev decryption input. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit Cslib Circuit.Ops Circuit.Direct
open Regev.Math (dim width)
set_option autoImplicit false

def extractBits (x : List Bool) (base count : Nat) :=
  (List.range count).map fun i => x.getD (base + 2*i) false

@[simp] theorem extractBits_length (x : List Bool) (base count : Nat) :
    (extractBits x base count).length = count := by simp [extractBits]

theorem extract_read (x : List Bool) (base count size : Nat) (h : base+2*count ≤ size) :
    (List.range count).map (fun k => (chunks size 1 x).toArray[base+2*k]!) =
      bitsToNats (extractBits x base count) := by
  unfold bitsToNats extractBits
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_toArray, getElem_chunks]
  simp only [Nat.mul_one,Function.comp_apply]
  generalize e : base + 2*k = j
  have he : x.getD j false = (x.drop j).headD false := by simp [List.getD]
  rw [he]
  cases x.drop j with
  | nil => rfl
  | cons b bs => cases b <;> rfl

def decObservation (k : Nat) (x : List Bool) : Bool :=
  let n := dim k
  let w := width k
  let sk := extractBits x (2*k+2) (n*w)
  let ct := extractBits x (2*k+2*(n*w)+3) (n*w+w)
  let s := chunks n w sk
  let u := chunks n w (ct.take (n*w))
  let v := (chunks 1 w ((ct.drop (n*w)).take w)).headD 0
  let d := sumRange n (fun j => s.getD j 0 * u.getD j 0) % 2^w
  ((v+(2^w-d)+2^w/4)%2^w).testBit (w-1)

set_option maxHeartbeats 1400000 in
theorem dec_all (κ : Nat) (x : List Bool) :
    (prog κ "Dec").runOracle x = .pure [true,decObservation κ x,false] := by
  have hS : 0 < dim κ * width κ := by
    have : 0 < dim κ := by simp [dim]
    have : 0 < width κ := by simp [width]
    positivity
  have hC : 0 < dim κ * width κ + width κ := by omega
  have hs1 : 2 * κ + 2 + 2 * (dim κ * width κ) ≤
      2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3 := by omega
  have hs2 : 2 * κ + 2 * (dim κ * width κ) + 3 + 2 * (dim κ * width κ + width κ) ≤
      2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3 := by omega
  simp only [prog, Program.runOracle, algorithm?_dec, Implementation.run, body_dec,
    ↓all_decide_lt]
  simp only [decAlg, decBody]
  regev_run [hS, hC, hs1, hs2]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, buffer?_eq, regev_buffers, hS, hs1, List.lookup]; done)
  regev_run [hS, hC, hs1, hs2, extract_read x (2*κ+2) (dim κ*width κ) _ hs1]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, bindVar, buffer?_eq, regev_buffers, hC, hs2, Store.put, List.lookup]; done)
  regev_run [hS, hC, hs1, hs2, extract_read x (2*κ+2) (dim κ*width κ) _ hs1,
    extract_read x (2*κ+2*(dim κ*width κ)+3) (dim κ*width κ+width κ) _ hs2, take_bitsToNats, drop_bitsToNats,
    natsToBits_bitsToNats,extractBits_length]
  have hfit : ∀ a : Nat, fit 1 [a] = [a] := fun _ => fit_of_length rfl
  simp only [hfit, natsToBits_toNat, OptionT.run_pure, pure_bind, List.map_cons, List.map_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left,
    wordOf_single, flatMap_bitsBE_one_bitsToNats]
  rfl

end SigabaNeo.Lattices.PKE.Regev
