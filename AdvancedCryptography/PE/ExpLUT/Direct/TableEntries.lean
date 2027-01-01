import PE.ExpLUT.Direct.TableCanonical

/-! Projection of the canonical table onto arbitrary-width entry ports. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND

open SigabaNeo.Circuit.Direct.Kernels
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
open AdvancedCryptography.PE.BranchingProgram Growing
namespace Tables
open TableSpec

variable {s t b n v l i j : Nat} {x : Bus} {bs : List Bool}

private theorem transition_bit (hs : 0 < s) (bs : List Bool) (u : Nat) (hj : j<t)
    (hi : i<tableAddress s) :
    stream (canonical hs t bs) ((j*2^tableAddress s+address s u)*tableAddress s+i) =
      (tableEntry hs (decodeLayerTable hs t bs) j u).testBit i := by
  have hu := address_lt hs u
  rw [transition hs bs (word_index hj hu) hi,div_word j hu,mod_word j hu]
  simp only [tableEntry_decode,address,tableIndex_eq,Nat.mod_mod]

private theorem last (hs : 0 < s) (bs : List Bool) (t u i : Nat) :
    (if i=0 then stream (canonical hs t bs)
      (t*2^tableAddress s*tableAddress s+address s u) else false) =
      (tableEntry hs (decodeLayerTable hs t bs) t u).testBit i := by
  rw [final_bit hs t bs (address_lt hs u)]
  simp only [tableEntry_decode,address,tableIndex_eq,Nat.mod_mod,lt_self_iff_false,
    ite_false,Nat.testBit_bool_toNat]
  cases i <;> simp [stream,rd]

theorem entry_bit (hs : 0 < s) (hy : ∀ i < t*2^tableAddress s*tableAddress s+2^tableAddress s,
    x i = stream (canonical hs t bs) i) (hj : j < (t+1)*2^b) (hi : i < b) :
    (tableEntries s (tableAddress s) b t).run x (j*b+i) =
      (tableEntry hs (decodeLayerTable hs t bs) (j/2^b) (j%2^b)).testBit i := by
  let a := tableAddress s
  let r := 2^a
  let u := j%2^b
  let k := j/2^b
  have hk : k<t+1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hj
  have hu : address s u < r := address_lt hs u
  simp only [tableEntries,wires_run,Function.comp_apply,div_word j hi,mod_word j hi]
  by_cases he : k=t
  · rw [ite_eq_left he,show j/2^b=t from he,← last hs bs t u i]
    split
    · exact hy _ (Nat.add_lt_add_left hu _)
    · rfl
  · rw [ite_eq_right he]
    have hkt : k<t := by omega
    by_cases hit : i<a
    · have hp : (k*r+address s u)*a+i<t*r*a := word_index (word_index hkt hu) hit
      rw [ite_eq_left hit,← transition_bit hs bs u hkt hit]
      exact hy _ (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))
    · rw [ite_eq_right hit]
      have hs' : s < 2^a := by have : 256*s ≤ 2^a := le_pow_tableAddress s;omega
      have hl : tableEntry hs (decodeLayerTable hs t bs) k u < s := by
        simp only [tableEntry_decode,hkt,ite_true]
        exact Nat.mod_lt _ hs
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hl.trans hs')
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hit)))]
      rfl

theorem entries (hs : 0 < s) (b : Nat) (hy : ∀ i < t*2^tableAddress s*tableAddress s+2^tableAddress s,
    x i = stream (canonical hs t bs) i) :
    portOut ((t+1)*2^b) b ((tableEntries s (tableAddress s) b t).run x) =
      (List.range (t+1)).flatMap fun k => (List.range (2^b)).map fun u =>
        tableEntry hs (decodeLayerTable hs t bs) k u % 2^b := by
  rw [portOut_map (fun j => tableEntry hs (decodeLayerTable hs t bs) (j/2^b) (j%2^b))]
  · rw [grouped]
    apply List.flatMap_congr
    intro j _
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [div_word j hi,mod_word j hi]
  · intro j hj i hi
    rw [Nat.zero_add]
    exact entry_bit hs hy hj hi

end Tables

end AdvancedCryptography.ExpLUT.Arch.NAND
