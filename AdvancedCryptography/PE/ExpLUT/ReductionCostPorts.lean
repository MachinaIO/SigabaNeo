import PE.ExpLUT.ReductionCostBuffers
import SigabaNeoStd.Circuit.Ports.Cost

/-!
# Query and answer port costs

The adversary pays for each region's product of count and width. Neither factor has a separate
bound. We use the shared port bounds on that product and charge the original size expressions
to the description of the region, even when one factor vanishes.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program
open SigabaNeo.Circuit.Ports (wk_qr wk_lr wk_pw Cd)

def machines : ℕ :=
  oQR.impl.size + oLR.impl.size + oPW.impl.size + oConst.impl.size + oAndNot.impl.size

private theorem five_bounds (a b c d e : ℕ) :
    let s := a + b + c + d + e
    a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s ∧ e ≤ s := by
  dsimp
  omega

/-- Keep the common cost bound abstract so arithmetic never expands a machine. -/
private theorem port_bounds : ∃ c : ℕ,
    Cd Ports.oConst Ports.ob_oConst + 1 ≤ c ∧ Cd Ports.oAndNot Ports.ob_oAndNot + 1 ≤ c ∧
    Cd Ports.oLR Ports.ob_oLR + 1 ≤ c ∧ Cd Ports.oQR Ports.ob_oQR + 1 ≤ c ∧
    Cd Ports.oPW Ports.ob_oPW + 1 ≤ c :=
  ⟨_, five_bounds _ _ _ _ _⟩

def Cs : ℕ := Classical.choose port_bounds

theorem hc_Const : Cd Ports.oConst Ports.ob_oConst + 1 ≤ Cs :=
  (Classical.choose_spec port_bounds).1

theorem hc_AndNot : Cd Ports.oAndNot Ports.ob_oAndNot + 1 ≤ Cs :=
  (Classical.choose_spec port_bounds).2.1

theorem hc_LR : Cd Ports.oLR Ports.ob_oLR + 1 ≤ Cs :=
  (Classical.choose_spec port_bounds).2.2.1

theorem hc_QR : Cd Ports.oQR Ports.ob_oQR + 1 ≤ Cs :=
  (Classical.choose_spec port_bounds).2.2.2.1

theorem hc_PW : Cd Ports.oPW Ports.ob_oPW + 1 ≤ Cs :=
  (Classical.choose_spec port_bounds).2.2.2.2

theorem machine_bounds :
    oQR.impl.size ≤ machines ∧ oLR.impl.size ≤ machines ∧ oPW.impl.size ≤ machines ∧
      oConst.impl.size ≤ machines ∧ oAndNot.impl.size ≤ machines :=
  five_bounds _ _ _ _ _

/-- A common allowance for one operation around the own code. -/
def allowance (M : ℕ) : ℕ :=
  machines + 64 * (M + 1) + M * M + Cs * (16 * (2 * M + 1) ^ 8)

theorem allowance_poly {g : Point → ℕ} (h : Poly 1 g) :
    Poly 8 fun p ↦ allowance (g p) := by
  have h1 := (Est.const (a := plane) (k := 0) 64).mul (h.add (.const 1))
  have h2 := (((Est.const (a := plane) (k := 0) 2).mul h).add (.const 1)).pow 8
  have h3 := (Est.const (a := plane) (k := 0) Cs).mul
    ((Est.const (a := plane) (k := 0) 16).mul h2)
  exact (((Est.const machines).add (h1.mono (by decide))).add
    ((h.mul h).mono (by decide))).add h3

theorem work_allowance (M : ℕ) : Cs * (16 * (2 * M + 1) ^ 8) ≤ allowance M :=
  Nat.le_add_left _ _

theorem len_fr (b : String) : refLen (fr b) = 2 + b.length := by
  simp [refLen, fr, indexLen, sizeLen]
  omega

theorem len_frc (b : String) (n : ℕ) : refLen (frc b n) = 2 + b.length + Nat.size n := by
  simp [refLen, frc, indexLen, sizeLen]
  omega

theorem size_bound (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem len_seq (ns : List Node) : nodeLen (.seq ns) = 1 + (ns.map nodeLen).sum := by
  rw [nodeLen, nodeLenAll_eq]

theorem work_seq (H : Implementation) (k : ℕ) (env : String → ℕ) (ns : List Node) :
    exactWork H k (.seq ns) env = (ns.map fun n ↦ exactWork H k n env).sum := by
  rw [exactWork, exactWorkAll_eq]

def charge (H : Implementation) (k : ℕ) (env : String → ℕ) (n : Node) : ℕ :=
  nodeLen n + exactWork H k n env

theorem charge_seq (H : Implementation) (k : ℕ) (env : String → ℕ) (ns : List Node) :
    charge H k env (.seq ns) = 1 + (ns.map (charge H k env)).sum := by
  unfold charge
  rw [len_seq, work_seq, List.sum_map_add, Nat.add_assoc]

theorem call_len {op : Op} {ps : List Size} {ins outs : List Ref}
    (M r : ℕ) (hm : op.impl.size ≤ machines)
    (hp : 1 + (ps.map sizeLen).sum + ((ins ++ outs).map refLen).sum ≤ 64 * (M + 1) + r) :
    nodeLen (.call op ps ins outs) ≤ allowance M + r := by
  rw [nodeLen]
  unfold allowance
  omega

abbrev Region := Ref × Size × Size

def readOne (C : Consts) (t : Region) : Node :=
  .call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L, cs C.W] [t.1, fr "r.ql"] [fr "r.q", fr "r.ql"]

def readPair (C : Consts) (t u : Region) : Node :=
  .call oQR [t.2.1, t.2.2, u.2.1, u.2.2, cs C.L, cs C.W] [t.1, u.1] [fr "r.q", fr "r.ql"]

def writeFirst (C : Consts) (t : Region) : Node :=
  .call oPW [t.2.1, t.2.2, cs C.Lans, cs C.W] [fr "r.ans", fr "r.al"] [t.1, fr "r.l"]

def writeRest (C : Consts) (t : Region) : Node :=
  .call oLR [t.2.1, t.2.2, cs C.W] [fr "r.l"] [t.1]

abbrev write (C : Consts) (xs : List Region) :=
  writeAnswer C xs (fr "r.ans") C.Lans (fr "r.al")

section Sum

variable (C : Consts) (f : Node → ℕ) (g : Region → ℕ)
  (hs : ∀ ns, f (.seq ns) ≤ 1 + (ns.map f).sum)

include hs in
theorem pay_read (xs : List Region)
    (h1 : ∀ t ∈ xs, f (readOne C t) ≤ g t)
    (h2 : ∀ t ∈ xs, ∀ u ∈ xs, f (readPair C t u) ≤ g t + g u) :
    f (readQuery C xs) ≤ 1 + (xs.map g).sum := by
  match xs with
  | [] => exact hs []
  | [t] =>
    refine (hs [readOne C t]).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.add_le_add le_rfl (h1 t List.mem_cons_self)
  | t :: u :: rest =>
    refine (hs (rest.map (readOne C) ++ [readPair C t u])).trans ?_
    have hr := sum_map_mono (f ∘ readOne C) g rest fun z hz ↦
      h1 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hu := h2 t List.mem_cons_self u (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

include hs in
theorem pay_write (xs : List Region)
    (h1 : ∀ t ∈ xs, f (writeFirst C t) ≤ g t) (h2 : ∀ t ∈ xs, f (writeRest C t) ≤ g t) :
    f (write C xs) ≤ 1 + (xs.map g).sum := by
  match xs with
  | [] => exact hs []
  | t :: rest =>
    refine (hs (writeFirst C t :: rest.map (writeRest C))).trans ?_
    have hr := sum_map_mono (f ∘ writeRest C) g rest fun z hz ↦
      h2 z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, List.map_map, List.sum_cons]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (h1 t List.mem_cons_self) hr)

end Sum

section Bounds

variable {C : Consts} {H : Implementation} {M D : ℕ} (h : Resources C H M D)

theorem region_len (M : ℕ) (xs : List Region) :
    (xs.map fun t ↦ allowance M + rl t).sum ≤ (allowance M + 1) * (xs.map rl).sum := by
  refine sum_map_le_mul _ _ _ _ fun t _ ↦ ?_
  have h1 : 1 ≤ rl t := (one_le_refLen t.1).trans (by unfold rl; omega)
  have := Nat.le_mul_of_pos_right (allowance M) h1
  rw [Nat.add_mul, one_mul]
  omega

theorem port_write_len {L W : ℕ} (hL : L ≤ M) (hW : W ≤ M) (t : Region) :
    nodeLen (.call oPW [t.2.1, t.2.2, cs L, cs W] [fr "r.ans", fr "r.al"] [t.1, fr "r.l"]) ≤
      allowance M + rl t := by
  have := size_bound L
  have := size_bound W
  refine call_len M _ machine_bounds.2.2.1 ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, sizeLen, len_fr, rl, show "r.ans".length = 5 from rfl,
    show "r.al".length = 4 from rfl, show "r.l".length = 3 from rfl]
  omega

theorem len_region_len {W : ℕ} (hW : W ≤ M) (t : Region) :
    nodeLen (.call oLR [t.2.1, t.2.2, cs W] [fr "r.l"] [t.1]) ≤ allowance M + rl t := by
  have := size_bound W
  refine call_len M _ machine_bounds.2.1 ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, sizeLen, len_fr, rl, show "r.l".length = 3 from rfl]
  omega

include h

theorem read_len (xs : List Region) :
    nodeLen (readQuery C xs) ≤ 1 + (allowance M + 1) * (xs.map rl).sum := by
  have := h.L
  have := h.W
  have := size_bound C.L
  have := size_bound C.W
  have hq : "r.q".length = 3 := rfl
  have hl : "r.ql".length = 4 := rfl
  refine (pay_read C nodeLen (fun t ↦ allowance M + rl t) (fun ns ↦ (len_seq ns).le) xs
    ?_ ?_).trans (Nat.add_le_add le_rfl (region_len M xs))
  · intro t _
    unfold readOne
    refine call_len M _ machine_bounds.1 ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.cons_append, List.nil_append, sizeLen, Nat.size_zero, len_fr, hq, hl, rl]
    omega
  · intro t _ u _
    unfold readPair
    refine le_trans (b := allowance M + (rl t + rl u)) ?_ (by omega)
    refine call_len M _ machine_bounds.1 ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.cons_append, List.nil_append, sizeLen, len_fr, hq, hl, rl]
    omega

theorem write_len (xs : List Region) :
    nodeLen (write C xs) ≤ 1 + (allowance M + 1) * (xs.map rl).sum := by
  exact (pay_write C nodeLen (fun t ↦ allowance M + rl t) (fun ns ↦ (len_seq ns).le) xs
    (fun t _ ↦ port_write_len h.answer h.W t) (fun t _ ↦ len_region_len h.W t)).trans
      (Nat.add_le_add le_rfl (region_len M xs))

theorem read_work (k : ℕ) (env : String → ℕ) (xs : List Region)
    (hg : ∀ t ∈ xs, gq k env t ≤ M) :
    exactWork H k (readQuery C xs) env ≤ 1 + xs.length * allowance M := by
  have hL : C.L ≤ 2 * M := by have := h.L; omega
  have hW : C.W ≤ 2 * M := by have := h.W; omega
  have hs (ns : List Node) :
      exactWork H k (.seq ns) env ≤ 1 + (ns.map fun n ↦ exactWork H k n env).sum := by
    rw [work_seq]; omega
  refine (pay_read C (fun n ↦ exactWork H k n env) (fun _ ↦ allowance M) hs xs ?_ ?_).trans
    (by simp)
  · intro t ht
    refine (wk_qr hc_QR H k env [t.1, fr "r.ql"] [fr "r.q", fr "r.ql"] t.2.1 t.2.2
      (cs 0) (cs 0) (cs C.L) (cs C.W) (2 * M) ?_ hL hW).trans (work_allowance M)
    have := hg t ht
    simp only [gq, Size.eval] at this ⊢
    omega
  · intro t ht u hu
    refine (wk_qr hc_QR H k env [t.1, u.1] [fr "r.q", fr "r.ql"] t.2.1 t.2.2
      u.2.1 u.2.2 (cs C.L) (cs C.W) (2 * M) ?_ hL hW).trans
      ((work_allowance M).trans (Nat.le_add_right _ _))
    have := Nat.add_le_add (hg t ht) (hg u hu)
    rw [two_mul]
    exact this

theorem write_work (k : ℕ) (env : String → ℕ) (xs : List Region)
    (hg : ∀ t ∈ xs, gq k env t ≤ M) :
    exactWork H k (write C xs) env ≤ 1 + xs.length * allowance M := by
  have hL : C.Lans ≤ 2 * M := by have := h.answer; omega
  have hW : C.W ≤ 2 * M := by have := h.W; omega
  have hs (ns : List Node) :
      exactWork H k (.seq ns) env ≤ 1 + (ns.map fun n ↦ exactWork H k n env).sum := by
    rw [work_seq]; omega
  refine (pay_write C (fun n ↦ exactWork H k n env) (fun _ ↦ allowance M) hs xs ?_ ?_).trans
    (by simp)
  · intro t ht
    exact (wk_pw hc_PW H k env [fr "r.ans", fr "r.al"] [t.1, fr "r.l"] t.2.1 t.2.2 (cs C.Lans)
      (cs C.W) (2 * M) ((hg t ht).trans (by omega)) hL hW).trans (work_allowance M)
  · intro t ht
    exact (wk_lr hc_LR H k env [fr "r.l"] [t.1] t.2.1 t.2.2 (cs C.W) (2 * M)
      ((hg t ht).trans (by omega)) hW).trans (work_allowance M)

end Bounds

end AdvancedCryptography.ExpLUT.Red.Cost
