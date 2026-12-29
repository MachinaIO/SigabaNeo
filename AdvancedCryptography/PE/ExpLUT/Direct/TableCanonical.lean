import SigabaNeoStd.Circuit.Direct.Compiler.Output
import PE.ExpLUT.Direct.TableWords

/-! The table check compares a reconstructed canonical encoding to the bounded input. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
open AdvancedCryptography.PE.BranchingProgram Growing
namespace Tables
open TableSpec


variable {s a n t l v i : Nat} {x y : Bus} {bs : List Bool}

structure Prepared (n v : Nat) (x : Bus) (bs : List Bool) : Prop where
  le : bs.length ≤ n
  lt : bs.length < 2^v
  data : ∀ i < n, x i = stream bs i
  length : Holds x n v bs.length

theorem prepare (hl : l < 2^v) (len : bs.length = n) (data : ∀ i < n, x i = stream bs i)
    (hx : Holds x n v l) : Prepared n v ((tableInput n v).run x) (bs.take l) := by
  rw [tableInput,pair_run]
  constructor
  · simp [len]
  · rw [List.length_take];omega
  · intro i hi
    rw [append_left hi,padded_bit _ hl hx i hi,stream_take,data i hi]
  · intro i hi
    rw [append_right,seq_run,limit_at _ hl (by intro j hj;rw [wire_at,hx j hj]) _ i hi,
      List.length_take,len]

theorem reconstruct (hs : 0 < s) (t : Nat) (h : Prepared n v x bs) :
    ∀ i < t*2^tableAddress s*tableAddress s + 2^tableAddress s,
      (tableCanonical s (tableAddress s) t n).run x i = stream (canonical hs t bs) i := by
  let a := tableAddress s
  let r := 2^a
  let d := t*r*a
  let raw := wires fun i => if i < n then .input i else .lit false
  have hx (i : Nat) : raw.run x i = stream bs i := by
    by_cases hi : i < n
    · simp [raw,wires_run,hi,Pin.read,h.data i hi]
    · simp [raw,wires_run,hi,Pin.read,stream_after (h.le.trans (Nat.le_of_not_lt hi))]
  have hs' : s < 2^a := by have : 256*s ≤ 2^a := le_pow_tableAddress s;omega
  let rows := batch (t*r) a (fun j => pins ((j/r*r + address s (j%r))*a)) (reduceBy a a s)
  have hrows : ∀ i < t*r*a, rows.run (raw.run x) i = stream (canonical hs t bs) i := by
    apply by_word
    intro j hj i hi
    have hj' : j/r < t := (Nat.div_lt_iff_lt_mul (by unfold r;positivity)).mpr hj
    rw [transition hs bs hj hi,tableEntry_decode]
    change rows.run _ _ = (if j/r < t then
      blkv a bs (a * (r * (j/r) + (j%r)%(256*s))) % s else _).testBit i
    rw [ite_eq_left hj',Nat.mul_comm a,Nat.mul_comm r (j/r),← tableIndex_eq]
    unfold rows
    rw [batch_at _ _ _ j hj i hi]
    exact reduced hs hs' hx _ hi
  intro i hi
  rw [tableCanonical,seq_run,pair_run]
  by_cases hlt : i<d
  · rw [append_left hlt]
    exact hrows i hlt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    have hj : j<r := by change d+j<d+r at hi;omega
    change append d _ _ (d+j) = _
    rw [append_right,wires_run,final_bit hs t bs hj]
    exact hx _

theorem check (h : Prepared n v x bs) (cs : List Bool)
    (hc : cs.length = l) (hy : ∀ i < l, y i = stream cs i) :
    (tableCheck l n v).run (append l y x) 0 = decide (cs=bs) := by
  rw [tableCheck]
  split
  · have hn : cs ≠ bs := fun e => by have := h.le;rw [← e] at this;omega
    rw [decide_eq_false hn,constant_run];rfl
  · rename_i hl
    rw [band_bit,seq_run,isValue_bit _ h.lt
      (by intro j hj;rw [wire_at,Nat.add_assoc,append_right,h.length j hj]),via_run]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,Block.eq_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨he,hh⟩
      apply List.ext_getElem (hc.trans he)
      intro i hi hbi
      have hi' : i < l := by omega
      have e := hh i hi'
      simp only [Function.comp_apply,append_left hi',pins,Pin.read,Nat.zero_add,
        append_right,hy i hi',h.data i (by omega)] at e
      simpa [stream,List.getD,hi,hbi] using e
    · rintro rfl
      refine ⟨hc.symm,?_⟩
      intro i hi
      simp only [Function.comp_apply,append_left hi,pins,Pin.read,Nat.zero_add,
        append_right,hy i hi,h.data i (by omega)]

end Tables

end AdvancedCryptography.ExpLUT.Arch.NAND
