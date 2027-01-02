import PE.ExpLUT.ReductionCostPorts
import PE.ExpLUT.ReductionCostRefs

/-!
# A common bound on the handler

Each scratch buffer is cleared by a single copy. Together with the expanded own code and the
port bounds, this establishes the length and work hypotheses of the oracle transformation.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

def factor (M D : ℕ) : ℕ := D + 3 * (M * allowance M) + allowance M + 10

theorem factor_poly {f g : Point → ℕ} (hf : Poly 1 f) (hg : Poly 8 g) :
    Poly 9 fun p ↦ factor (f p) (g p) := by
  have ha := allowance_poly hf
  have hm := (Est.const (a := plane) (k := 0) 3).mul (hf.mul ha)
  exact (((hg.mono (by decide)).add hm).add (ha.mono (by decide))).add (.const 10)

theorem factor_pos (M D : ℕ) : 1 ≤ factor M D := by unfold factor; omega

def clearCopy (b : Buffer) : Node := .copy (fr b.name) (fr "r.Z") b.length

def clearWhere (C : Consts) (p : Buffer → Bool) : Node :=
  .seq (((scratch C).filter p).map fun b => .copy (fr b.name) (fr "r.Z") b.length)

section Charge

variable {C : Consts} {H : Implementation} {M D : ℕ} (h : Resources C H M D)

include h in
theorem clear_copy (k : ℕ) (env : String → ℕ) (b : Buffer) (hb : b ∈ scratch C) :
    charge H k env (clearCopy b) ≤ allowance M := by
  have ho := Oracle.mem_ownBuffers_of_scratch C hb
  have hs := h.small b ho
  obtain ⟨n, he, hn⟩ := hs.len
  have hw := (h.shape b.name (Stp.fresh_own C b ho) k env).2
  have hprod := Nat.mul_le_mul hn hw
  have := hs.name
  have := size_bound n
  have hz : "r.Z".length = 3 := rfl
  simp only [charge, clearCopy, nodeLen, len_fr, exactWork, leafGlue, eval_times,
    Program.raw_resolve, he, sizeLen, Size.eval, hz, allowance]
  change n * ((raw H).widthOf (fr b.name).buf).eval k env ≤ M * M at hprod
  omega

include h in
theorem clear_charge (k : ℕ) (env : String → ℕ) (p : Buffer → Bool) :
    charge H k env (clearWhere C p) ≤ 1 + M * allowance M := by
  rw [clearWhere, charge_seq, List.map_map]
  refine Nat.add_le_add le_rfl ((sum_le_len_mul _ (allowance M) _ ?_).trans
    (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans h.scratch)))
  exact fun b hb ↦ clear_copy h k env b (List.mem_filter.mp hb).1

theorem clear_pfx (C : Consts) (q : String) (p : Buffer → Bool) :
    (clearWhere C p).pfx q = clearWhere C p := by
  simp only [clearWhere, Node.pfx, Node.pfxAll_eq, List.map_map]
  apply congrArg Node.seq
  refine List.map_congr_left fun b hb ↦ ?_
  obtain ⟨n, he, -⟩ := (scratch_small C b (List.mem_filter.mp hb).1).len
  simp only [Function.comp_apply, Node.pfx, he]
  rfl

def part (C : Consts) (q : String) (j : ℕ) :=
  Node.pfx q (.seq [ownNode C (chanAlg j), clear1 C])

theorem pfx_pair (k : ℕ) (env : String → ℕ) (q : String) (a b : Node) (D B : ℕ)
    (ha : charge H k env (a.pfx q) ≤ D) (hb : charge H k env b ≤ B) (hp : b.pfx q = b) :
    charge H k env ((Node.seq [a, b]).pfx q) ≤ 1 + D + B := by
  simp only [Node.pfx, Node.pfxAll, charge_seq, hp, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
  exact Nat.add_le_add le_rfl (Nat.add_le_add ha hb)

theorem clear1_charge (k : ℕ) (env : String → ℕ) (h : Resources C H M D) :
    charge H k env (clear1 C) ≤ 1 + M * allowance M :=
  clear_charge h k env (fun b ↦ !ansNames.contains b.name)

theorem clear1_pfx (C : Consts) (q : String) : (clear1 C).pfx q = clear1 C :=
  clear_pfx C q (fun b ↦ !ansNames.contains b.name)

include h in
theorem part_charge (k : ℕ) (env : String → ℕ) (q : String) (hq : q.length ≤ M) (j : ℕ) :
    charge H k env (part C q j) ≤ 1 + D + (1 + M * allowance M) :=
  pfx_pair k env q (ownNode C (chanAlg j)) (clear1 C) D (1 + M * allowance M)
    (h.own k env q hq (chanAlg j) (Body.chanAlg_mem j)) (clear1_charge k env h) (clear1_pfx C q)

theorem clear2_charge (k : ℕ) (env : String → ℕ) (h : Resources C H M D) :
    charge H k env (clear2 C) ≤ 1 + M * allowance M :=
  clear_charge h k env (fun b ↦ ansNames.contains b.name)

private theorem block_len (k : ℕ) (env : String → ℕ) (o : String) (ins outs : List Region)
    (a b c d : Node)
    (hr : nodeLen a ≤ 1 + (allowance M + 1) * (ins.map rl).sum)
    (hp : charge H k env b ≤ 1 + D + (1 + M * allowance M))
    (hw : nodeLen c ≤ 1 + (allowance M + 1) * (outs.map rl).sum)
    (hc : charge H k env d ≤ 1 + M * allowance M) :
    nodeLen (.seq [a, b, c, d]) ≤ factor M D * (1 + o.length + ((ins ++ outs).map rl).sum) := by
  have h2 : allowance M + 1 ≤ factor M D := by unfold factor; omega
  have h3 := Nat.mul_le_mul_right (((ins ++ outs).map rl).sum) h2
  have : D + 2 * (1 + M * allowance M) + 4 ≤ factor M D := by unfold factor; omega
  simp only [len_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [List.map_append, List.sum_append, Nat.mul_add, Nat.mul_one] at h3 ⊢
  unfold charge at hp hc
  omega

private theorem block_work (k : ℕ) (env : String → ℕ) (i o : ℕ) (hn : i + o ≤ M)
    (a b c d : Node)
    (hr : exactWork H k a env ≤ 1 + i * allowance M)
    (hp : charge H k env b ≤ 1 + D + (1 + M * allowance M))
    (hw : exactWork H k c env ≤ 1 + o * allowance M)
    (hc : charge H k env d ≤ 1 + M * allowance M) :
    exactWork H k (.seq [a, b, c, d]) env ≤ factor M D := by
  have hl := Nat.mul_le_mul_right (allowance M) hn
  rw [add_mul] at hl
  unfold charge at hp hc
  simp only [work_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, factor]
  omega

include h in
theorem handle_len (q : String) (hq : q.length ≤ M) : LenOK (handle C q) (factor M D) := by
  intro o ins outs
  have h1 := Nat.le_mul_of_pos_left (1 + o.length + ((ins ++ outs).map rl).sum) (factor_pos M D)
  unfold handle
  split
  · split
    · rename_i j _ _
      exact block_len 0 (fun _ ↦ 0) o ins outs (readQuery C ins) (part C q j) (write C outs)
        (clear2 C) (read_len h ins) (part_charge h 0 (fun _ ↦ 0) q hq j) (write_len h outs)
        (clear2_charge 0 (fun _ ↦ 0) h)
    · simp only [nodeLen, List.nil_append, List.map_nil, List.sum_nil]
      omega
  · simp only [nodeLen, List.nil_append, List.map_nil, List.sum_nil]
    omega


include h in
theorem handle_work (A : Implementation) (q : String) (hq : q.length ≤ M)
    (hd : descLen A ≤ M) (k : ℕ) :
    WorkOK A (handle C q) H k (descLen A) M (factor M D) := by
  intro env o ins outs hn hg
  refine le_trans (b := factor M D) ?_ (Nat.le_mul_of_pos_right _ (by omega))
  have h1 := factor_pos M D
  unfold handle
  split
  · split
    · rename_i j _ _
      have hgl : (((ins ++ outs).map (topReg A)).map (gq k env)).sum ≤ M := by
        rw [sum_gq]
        exact hg
      have hb (t : Region) (ht : t ∈ ins.map (topReg A) ++ outs.map (topReg A)) :
          gq k env t ≤ M := by
        rw [← List.map_append] at ht
        exact (List.le_sum_of_mem (List.mem_map_of_mem (f := gq k env) ht)).trans hgl
      have hr := read_work h k env (ins.map (topReg A)) fun t ht ↦
        hb t (List.mem_append.mpr (Or.inl ht))
      have hw := write_work h k env (outs.map (topReg A)) fun t ht ↦
        hb t (List.mem_append.mpr (Or.inr ht))
      simp only [List.length_map] at hr hw
      exact block_work k env ins.length outs.length (hn.trans hd)
        (readQuery C (ins.map (topReg A))) (part C q j) (write C (outs.map (topReg A)))
        (clear2 C) hr (part_charge h k env q hq j) hw (clear2_charge k env h)
    · simpa only [exactWork, leafGlue, List.nil_append, List.map_nil, eval_sum, List.sum_nil,
        Nat.add_zero] using h1
  · simpa only [exactWork, leafGlue, List.nil_append, List.map_nil, eval_sum, List.sum_nil,
      Nat.add_zero] using h1

end Charge

end AdvancedCryptography.ExpLUT.Red.Cost
