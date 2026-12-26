import PE.ExpLUT.ReductionCostPorts
import PE.ExpLUT.ReductionCostRefs

/-!
# Cost of setting up the input and checking selection

The input word is initialized one bit at a time. For each adversary input region we pay only
for the region's description and the reduction's constants, even for arbitrarily large shapes.
-/

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red.Cost

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf SigabaNeo.Graph.OracleXf.Cost
open SigabaNeo.Program
open SigabaNeo.Examples.Regev.Red (Cs wk_const wk_lr wk_fc wk_andnot)

variable {C : Consts} {H : Implementation} {M D : ℕ}

theorem call_charge {op : Op} {ps : List Size} {ins outs : List Ref} {k : ℕ} {env : String → ℕ}
    (hm : op.impl.size ≤ machines)
    (hp : 1 + (ps.map sizeLen).sum + ((ins ++ outs).map refLen).sum ≤ 64 * (M + 1))
    (hw : exactWork H k (.call op ps ins outs) env ≤ Cs * (16 * (2 * M + 1) ^ 8)) :
    charge H k env (.call op ps ins outs) ≤ allowance M := by
  rw [charge, nodeLen]
  unfold allowance
  omega

theorem const_charge (k : ℕ) (env : String → ℕ) (n m : ℕ) (r : Ref)
    (hn : n ≤ M) (hm : m ≤ M) (hr : refLen r ≤ M + 10) :
    charge H k env (.call oConst [cs n, cs m] [] [r]) ≤ allowance M := by
  refine call_charge machine_bounds.2.2.2.1 ?_ (wk_const H k env [] [r] (2 * M) (cs n) (cs m)
    (show n ≤ 2 * M by omega) (show m ≤ 2 * M by omega))
  have := size_bound n
  have := size_bound m
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append, sizeLen]
  omega

theorem fill_length (C : Consts) (A : Implementation) (ins : List String)
    (shapes : List (ℕ × ℕ)) : (fillInputs C A ins shapes).length ≤ ins.length + 1 := by
  unfold fillInputs
  split
  · simp
  · rename_i b n w rest he
    have := congrArg List.length he
    simp only [List.length_zip, List.length_cons] at this
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    omega

variable (h : Resources C H M D)
include h

theorem fill_charge (k : ℕ) (env : String → ℕ) (A : Implementation)
    (ins : List String) (shapes : List (ℕ × ℕ)) (hd : descLen A ≤ M)
    (hb : ∀ b ∈ ins, b.length ≤ M) (n : Node) (hn : n ∈ fillInputs C A ins shapes) :
    charge H k env n ≤ allowance M := by
  have hw := h.W
  have hi := h.input
  have := size_bound C.W
  have := size_bound C.inpLen
  have hap : ap.length = 1 := rfl
  have hil : "r.il".length = 4 := rfl
  have hin : "r.in".length = 4 := rfl
  have hinl : "r.inl".length = 5 := rfl
  unfold fillInputs at hn
  split at hn
  · simp at hn
  · rename_i b n w rest he
    have hbl : b.length ≤ M := hb b (List.of_mem_zip (he ▸ List.mem_cons_self)).1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hn
    rcases hn with (rfl | rfl) | ⟨⟨b', s'⟩, hm', rfl⟩
    · refine const_charge k env _ _ _ hw ((min_le_left _ _).trans hi) ?_
      rw [len_fr, hil]
      omega
    · refine call_charge machine_bounds.2.2.2.2.1 ?_ (wk_fc H k env _ _ _ _ (cs C.inpLen)
        (cs C.W) (2 * M) (show C.inpLen ≤ 2 * M by omega) (show C.W ≤ 2 * M by omega))
      have := sizeLen_lexp A b
      have := sizeLen_wexp A b
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
        List.nil_append, sizeLen, len_fr, hin, hinl, String.length_append, hap]
      omega
    · have : b'.length ≤ M := hb b' (List.of_mem_zip (he ▸ List.mem_cons_of_mem _ hm')).1
      refine call_charge machine_bounds.2.1 ?_ (wk_lr H k env _ _ _ _ (cs C.W) (2 * M)
        (show C.W ≤ 2 * M by omega))
      have := sizeLen_lexp A b'
      have := sizeLen_wexp A b'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
        List.nil_append, sizeLen, len_fr, hil, String.length_append, hap]
      omega

theorem bits_charge (k : ℕ) (env : String → ℕ) :
    ((inputBits C).map (charge H k env)).sum ≤ M * allowance M := by
  have hin := h.input
  have h1 : 1 ≤ M := by have := h.large; omega
  have hl : (inputBits C).length ≤ M := by
    unfold inputBits
    refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_zipIdx]
    exact hin
  refine (sum_le_len_mul _ (allowance M) _ ?_).trans (Nat.mul_le_mul_right _ hl)
  intro n hn
  obtain ⟨⟨b, i⟩, hm, he⟩ := List.mem_filterMap.mp hn
  have hi : i < C.inpLen := by simpa [Consts.inpLen] using List.snd_lt_of_mem_zipIdx hm
  cases b <;> simp at he
  subst n
  refine const_charge k env 1 1 _ h1 h1 ?_
  rw [len_frc, show "r.in".length = 4 from rfl]
  have := size_bound i
  omega

theorem setup_charge (k : ℕ) (env : String → ℕ) (A : Implementation)
    (ins : List String) (shapes : List (ℕ × ℕ)) (hd : descLen A ≤ M)
    (hi : ins.length ≤ M) (hb : ∀ b ∈ ins, b.length ≤ M) :
    charge H k env (setup C A ins shapes) ≤ 1 + D + (2 * M + 3) * allowance M := by
  have ho := h.own k env "" (by simp) "init" (by simp)
  rw [node_empty] at ho
  have hinit : charge H k env (ownNode C "init") ≤ D := ho
  have h1 : 1 ≤ M := by have := h.large; omega
  have hc := const_charge (H := H) k env 1 1 (fr "r.one1") h1 h1
    (by rw [len_fr, show "r.one1".length = 6 from rfl]; omega)
  have hl := const_charge (H := H) k env C.W C.inpLen (fr "r.inl") h.W h.input
    (by rw [len_fr, show "r.inl".length = 5 from rfl]; omega)
  have hbits := bits_charge h k env
  have hf := (sum_le_len_mul _ _ _ (fill_charge h k env A ins shapes hd hb)).trans
    (Nat.mul_le_mul_right _ ((fill_length C A ins shapes).trans (Nat.add_le_add_right hi 1)))
  rw [setup, charge_seq, List.map_append, List.sum_append, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_mul,
    Nat.mul_assoc, Nat.one_mul] at hf ⊢
  omega

theorem gather_charge (k : ℕ) (env : String → ℕ) :
    charge H k env (.gather (fr "r.t2") "r.one1" (fr "r.t")) ≤ allowance M := by
  obtain ⟨hl, hw⟩ := h.shape "r.one1" (Body.fresh_r' "one1") k env
  have := Nat.mul_le_mul hl hw
  have ht := (h.shape "r.t" (Body.fresh_r' "t") k env).2
  have hd := (h.shape "r.t2" (Body.fresh_r' "t2") k env).2
  simp only [charge, nodeLen, len_fr, exactWork, leafGlue, eval_sum, eval_times,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, allowance,
    show "r.one1".length = 6 from rfl, show "r.t".length = 3 from rfl,
    show "r.t2".length = 4 from rfl]
  change ((raw H).widthOf (fr "r.t").buf).eval k env ≤ M at ht
  change ((raw H).widthOf (fr "r.t2").buf).eval k env ≤ M at hd
  omega

theorem check_charge (k : ℕ) (env : String → ℕ) :
    charge H k env selCheck ≤ 1 + 2 * allowance M := by
  have ha : charge H k env (.call oAndNot [] [fr "r.one1", fr "r.sel"] [fr "r.t"]) ≤
      allowance M := by
    refine call_charge machine_bounds.2.2.2.2.2 ?_ (wk_andnot H k env _ _ (2 * M))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append, len_fr, show "r.one1".length = 6 from rfl, show "r.sel".length = 5 from rfl,
      show "r.t".length = 3 from rfl]
    omega
  have := gather_charge h k env
  simp only [selCheck, charge_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end AdvancedEncryption.ExpLUT.Red.Cost
