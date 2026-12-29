import PE.ExpLUT.CoeffFFT
import PE.ExpLUT.RunStripeExecute

/-!
# Public address bit planes

One scan per requested bit. WideDigit accepts a public digit number, so
there is no need to do a separate halving pass for each skipped bit.
U[0] holds the unit. B[0] is a private running address.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.BitPlanes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid

/-- Counter plus a round trip for every unit-stride reference. -/
private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

variable {D : Dims} {κ S L d i : ℕ} {p : Plan} {e : Env} {s : Bank D}
  {dst : String} {len bit : Size}

def mask (D : Dims) (f : ℕ → Bool) : Mem D := fun i => (f i).toNat

def plane (D : Dims) (d : ℕ) : Mem D := mask D (fun i => i.testBit d)

theorem canonical (D : Dims) (f : ℕ → Bool) (i : ℕ) :
    (mask D f i).val = (f i).toNat := by
  rw [mask, ZMod.val_natCast, Nat.mod_eq_of_lt]
  cases f i
  · exact lt_trans Nat.zero_lt_one D.one_lt_q
  · exact D.one_lt_q

theorem digit (hi : i < D.q) (d : ℕ) :
    (slice 1 d (i : ZMod D.q).val : ZMod D.q) = plane D d i := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have h := LogHalf.toNat_testBit_zero (i / 2^d)
  rw [Nat.testBit_div_two_pow] at h
  simpa [plane, mask, slice] using congrArg (Nat.cast : ℕ → ZMod D.q) h.symm

private theorem index (b : String) : (cell b).idx.eval κ (bindVar e "c" i) = i := by
  simp [cell, Index.eval, Size.eval, bindVar]

private theorem fits {b : String} (hi : i < cap D p b) :
    FitsRef D κ p (bindVar e "c" i) (cell b) := by
  unfold FitsRef
  rw [index]
  exact ⟨hi, by decide⟩

private theorem read (b : String) : get s κ (bindVar e "c" i) (cell b) = s b i := by
  rw [Stripes.get, index]
  rfl

private theorem write (b : String) (v : ZMod D.q) :
    set s κ (bindVar e "c" i) (cell b) v = put s b i v := by
  rw [Stripes.set, index]
  rfl

private theorem overwrite (s : Bank D) (z : String) (i : ℕ) (u v : ZMod D.q) :
    put (put s z i u) z i v = put s z i v := by
  simp [put, Function.update_idem]

private theorem run_step (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hc : s "B" 0 = i) (hi : i < D.q) (hf : i < cap D p dst)
    (hb : dst ≠ "B") (hU : dst ≠ "U") (hd : bit.eval κ (bindVar e "c" i) = d) :
    Runs D κ p (bindVar e "c" i) (step dst bit) s
      (put (put s dst i (plane D d i)) "B" 0 (↑(i+1 : ℕ))) := by
  have hk' : bindVar e "c" i "K" = D.K := by simp [bindVar, hk]
  have b : FitsRef D κ p (bindVar e "c" i) (ptr "B") := local_fits (by decide)
  have u : FitsRef D κ p (bindVar e "c" i) (ptr "U") := local_fits (by decide)
  have h := Runs.bit (s := s) (i := bit) hk' (fits hf) b
  rw [write, hd, show get s κ (bindVar e "c" i) (ptr "B") = i from hc, digit hi] at h
  let t := put s dst i (plane D d i)
  have r : Runs D κ p (bindVar e "c" i) (add (ptr "B") (ptr "B") (ptr "U")) t
      (put t "B" 0 (t "B" 0 + t "U" 0)) := Runs.add hk' b b u
  have he : t "B" 0 + t "U" 0 = ↑(i+1 : ℕ) := by
    simp [t, put, Ne.symm hb, Ne.symm hU, hc, hu]
  rw [he] at r
  exact .cons h (.cons r .nil)

/-- Full postcondition, including preservation outside the output window. -/
structure Result (s t : Bank D) (dst : String) (L d : ℕ) : Prop where
  frame : Preserves s t ["B",dst]
  cursor : t "B" 0 = L
  rest : Inside (s "B") (t "B") 0 1
  data : Has (t dst) 0 L (plane D d)
  tail : Inside (s dst) (t dst) 0 L

/-- The expression for the bit number may depend on outer loop variables.
The loop itself binds only c. No positivity or power of two is required for L. -/
theorem run (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hl : len.eval κ e = L) (hq : L < D.q) (hf : L ≤ cap D p dst)
    (hb : dst ≠ "B") (hU : dst ≠ "U") (hd : ∀ j < L, bit.eval κ (bindVar e "c" j) = d) :
    ∃ t, Runs D κ p e (generate dst len bit) s t ∧ Result s t dst L d := by
  let a := put s "B" 0 0
  have u : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have b : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have r := Runs.sub (s := s) hk b u u
  rw [sub_self] at r
  have init : Result s a dst 0 d := by
    constructor
    · exact (put_frame _ _ _ _).more (by simp)
    · simp [a, put]
    · intro j hj
      simp [a, put, show j ≠ 0 by omega]
    · intro j hj; omega
    · intro j _
      simp [a, put, hb]
  suffices h : ∃ t, Runs D κ p e (.loop "c" len (step dst bit)) a t ∧ Result s t dst L d by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, .cons r (.cons ht .nil), he⟩
  refine Runs.loop_inv (I := fun j v => Result s v dst j d) hl init ?_
  intro j hj v hv
  have vU : v "U" 0 = 1 := by rw [hv.frame "U" (by simp [Ne.symm hU]), hu]
  refine ⟨_, run_step hk vU hv.cursor (hj.trans hq) (hj.trans_le hf) hb hU (hd j hj), ?_⟩
  constructor
  · intro x hx
    have fr := hv.frame x hx
    simp at hx
    simp [put, hx.1, hx.2, fr]
  · simp [put]
  · intro i hi
    simp [put, show i ≠ 0 by omega, Ne.symm hb, hv.rest i hi]
  · intro i hi
    by_cases h : i = j
    · simp [put, hb, h]
    · simpa [put, hb, h] using hv.data i (by omega)
  · intro i hi
    simp [put, hb, show i ≠ j by omega, hv.tail i (by omega)]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m}

theorem execute (buf : BuffersOK S) (hc : H.coins 0 = pure [])
    (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hl : len.eval κ e = L) (hq : L < D.q) (hf : L ≤ cap D p dst)
    (hb : dst ≠ "B") (hU : dst ≠ "U") (hd : ∀ j < L, bit.eval κ (bindVar e "c" j) = d) :
    ∃ t, Realizes S κ H p e (generate dst len bit) s t ∧ Result s t dst L d := by
  obtain ⟨t, hr, ht⟩ := run hk hu hl hq hf hb hU hd
  exact ⟨t, lower_runs copy_bank (binary_bank read_bank write_bank) (digit_bank read_bank write_bank)
    (select_bank read_bank write_bank) buf hc hr hk rfl, ht⟩

/-- The raw canonical words in the output prefix. -/
theorem Result.words {t : Bank D} (h : Result s t dst L d) (hi : i < L) :
    (t dst i).val = (i.testBit d).toNat := by
  have he := h.data i hi
  rw [zero_add] at he
  rw [he]
  exact canonical D _ _

namespace Cost

/-- Example dimensions for the enlarged ring. The scan itself takes arbitrary lengths. -/
def exponent (S : ℕ) : Size := CoeffFFT.Budget.logLength S + .clog2 (.add ell 1)
def length (S : ℕ) : Size := .pow2 (exponent S)

def scan : Node := generate "Dg" "len" "d"

def layout (K L bit : Size) : Implementation where
  name := "Address digit"
  sizes := [("K", K), ("len", L), ("d", bit)]
  buffers := [⟨"U",1,"K"⟩, ⟨"B",1,"K"⟩, ⟨"Dg","len","K"⟩]
  algorithms := [⟨"Plane", ["U"], ["Dg"], scan⟩]

def program (S d : ℕ) := layout (width S) (length S) (.const d)

-- As in Grid, use kernel reduction to check the circuit equations by reflexivity.
set_option maxRecDepth 10000

theorem valid (S d : ℕ) : (program S d).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

def expanded (K L j : Size) : Size :=
  let ar := K + (K+K+K)
  let digitCost := (K+1+(j+1*j)) + (K+K)
  ar + L * ((digitCost + ar) + (1+2*K))

theorem work_expanded (S d : ℕ) :
    scan.work (program S d) = expanded (width S) (length S) (.const d) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S d κ : ℕ) :
    (scan.work (program S d)).evalK κ =
      4 * (width S).evalK κ + (length S).evalK κ * (9*(width S).evalK κ + 2 + 2*d) := by
  rw [work_expanded]
  simp only [expanded, Size.evalK, Size.eval]
  ring

theorem room (S κ : ℕ) : (length S).evalK κ < (dims S κ).q := by
  let l := Nat.clog 2 (κ+1)
  have he : (exponent S).evalK κ = addr S + 1 + 2*l + Nat.clog 2 (l+1) := rfl
  have hx : Nat.clog 2 (l+1) ≤ l := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hv : addr S + 16 + 4*l ≤ volume S κ :=
    Nat.le_mul_of_pos_left (logUnit S κ) (by have := sixteen_le_unit S κ; omega)
  have h : (exponent S).evalK κ + 2 ≤ (dims S κ).K := by
    change _ ≤ 8 * volume S κ
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add, show 2^2 = 4 by decide] at hp
  have := Nat.two_pow_pos ((exponent S).evalK κ)
  change 2^((exponent S).evalK κ) < 2^(dims S κ).K - 1
  omega

private theorem bound {R : ℕ} (hd : d < R) (hq : 2^R < D.q) :
    4 * D.K + 2^R * (9*D.K + 2 + 2*d) ≤ 13 * 2^R * D.K := by
  have h : R < D.K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hq.trans_le D.q_le)
  have h1 := Nat.mul_le_mul_left (2^R) (show 9*D.K + 2 + 2*d ≤ 11*D.K by omega)
  have h2 := Nat.mul_le_mul_right D.K (show 2 ≤ 2^R from Nat.one_lt_two_pow (by omega))
  nlinarith

theorem work_le (S d κ : ℕ) (hd : d < (exponent S).evalK κ) :
    (scan.work (program S d)).evalK κ ≤ 13 * (length S).evalK κ * (width S).evalK κ := by
  rw [exact_work]
  exact bound hd (room S κ)

theorem budget_order (S : ℕ) :
    IsTheta (13 * length S * width S : Size).evalK ⟨3,2⟩ :=
  Size.order_sound (e := 13 * length S * width S) rfl

/-- The circuit has this order even for a different valid bit at each κ. -/
theorem work_order (S : ℕ) (choose : ℕ → ℕ) (hd : ∀ κ, choose κ < (exponent S).evalK κ) :
    IsTheta (fun κ => (scan.work (program S (choose κ))).evalK κ) ⟨3,2⟩ := by
  obtain ⟨c,k,hc,h⟩ := budget_order S
  refine ⟨c*2,k,by omega,?_⟩
  intro κ hk
  obtain ⟨h1,h2⟩ := h κ hk
  constructor
  · exact (work_le S _ κ (hd κ)).trans (h1.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply h2.trans
    rw [mul_assoc c]
    apply Nat.mul_le_mul_left
    change 13 * (length S).evalK κ * (width S).evalK κ ≤
      2 * (scan.work (program S (choose κ))).evalK κ
    rw [exact_work]
    nlinarith

/-- Concrete dimensions without a fixed relationship to κ. -/
def fixed (K R d : ℕ) : Implementation :=
  layout (.const K) (.pow2 (.const R)) (.const d)

theorem fixed_valid (K R d : ℕ) : (fixed K R d).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

private theorem fixed_expanded (k R d : ℕ) :
    scan.work (fixed (k+2) R d) = expanded (.const (k+2)) (.pow2 (.const R)) (.const d) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem fixed_work (D : Dims) (R d κ : ℕ) :
    (scan.work (fixed D.K R d)).evalK κ = 4 * D.K + 2^R * (9*D.K + 2 + 2*d) := by
  obtain ⟨k,hk⟩ : ∃ k, D.K = k+2 := ⟨D.K-2, (Nat.sub_add_cancel D.hK).symm⟩
  rw [hk, fixed_expanded]
  simp only [expanded, Size.evalK, Size.eval]
  ring

theorem fixed_le (D : Dims) (R d κ : ℕ) (hd : d < R) (hq : 2^R < D.q) :
    (scan.work (fixed D.K R d)).evalK κ ≤ 13 * 2^R * D.K := by
  rw [fixed_work]
  exact bound hd hq

end Cost

/-! ### Execution on three buffers

This version does not require any other scratch allocation or a Plan.
It works inside any implementation with the two indicated output widths.
-/
namespace Direct

variable {g : Implementation} {a : Store} {arr : Array ℕ} {sz szB : Size}

private theorem arithmetic {op : Op} {x y : ZMod D.q} {u v : String}
    {f : ZMod D.q → ZMod D.q → ZMod D.q}
    (hc : H.coins 0 = pure []) (hk : e "K" = D.K)
    (hg : g.buffer? "B" = some ⟨"B",szB,"K"⟩)
    (good : altGood D op f (fun _ => True))
    (hx : a.lookup u = some #[x.val]) (hy : a.lookup v = some #[y.val])
    (hb : a.lookup "B" = some arr) (hn : arr.size = 1) :
    (Node.run g κ H (.call op ["K"] [ptr u, ptr v] [ptr "B"]) e a : m Store) =
      pure (a.put "B" #[(f x y).val]) := by
  obtain ⟨p0,p1,hin,hout,hc0,hw0,hc1,hw1,hreq,hrand,hmean⟩ := good
  have hp : pvOf κ e ["K"] = [D.K] := by simp [pvOf, Size.eval, hk]
  have r := run_call_2_1 g κ H (op := op) (ps := ["K"]) (env := e)
    (r0 := ptr u) (r1 := ptr v) (r := ptr "B") (Y := fun _ => [(f x y).val]) hin hout
    hx (by rw [hp,hc0]; exact le_rfl)
    (by rw [hp,hc0,hw0]; exact List.forall_mem_singleton.mpr (word_bound x))
    hy (by rw [hp,hc1]; exact le_rfl)
    (by rw [hp,hc1,hw1]; exact List.forall_mem_singleton.mpr (word_bound y))
    (by rw [hp]; exact hreq _)
    (by rw [hp,hc0,hc1]; simpa [Schoolbook.word_eq, ptr, Index.eval, Size.eval] using hmean x y trivial)
    hb hg (by intro cs; rw [hn]; exact le_rfl)
    (by intro cs; simpa [Size.eval,hk] using word_bound (f x y))
  rw [r, hp, hrand, hc, LawfulFailure.pure_eq, pure_bind]
  change pure (a.put "B" (wr arr 0 [(f x y).val])) = _
  rw [wr_all _ _ (by rw [hn]; rfl)]

private theorem extract (hc : H.coins 0 = pure []) (hk : e "K" = D.K)
    (hg : g.buffer? dst = some ⟨dst,sz,"K"⟩)
    (hb : a.lookup "B" = some #[i]) (ha : a.lookup dst = some arr)
    (hd : bit.eval κ (bindVar e "c" i) = d) (hi : i < D.q) (hn : i < arr.size) :
    (Node.run g κ H (.call ⟨WideDigit,WideDigit.tm⟩ ["K",1,bit] [ptr "B"] [cell dst])
      (bindVar e "c" i) a : m Store) =
      pure (a.put dst (wr arr i [(i.testBit d).toNat])) := by
  let env := bindVar e "c" i
  let x : ZMod D.q := i
  have hv : x.val = i := by rw [show x = (i : ZMod D.q) from rfl, ZMod.val_natCast,
    Nat.mod_eq_of_lt hi]
  have hk' : env "K" = D.K := by simp [env, bindVar, hk]
  have hp : pvOf κ env ["K",1,bit] = [D.K,1,d] := by
    simp only [pvOf, List.map_cons, List.map_nil, Size.eval, hk', show bit.eval κ env = d from hd]
  have hbit : WideDigitTM.value D.K 1 d i = (i.testBit d).toNat := by
    have h : WideDigitTM.value D.K 1 d x.val = (slice 1 d x.val : ZMod D.q).val := by
      unfold slice
      rw [pow_mul]
      exact WideDigitTM.residue (K := D.K) 1 d x
    have h' := h.trans (congrArg ZMod.val (digit hi d))
    rw [hv] at h'
    exact h'.trans (canonical D _ _)
  have hw : (i.testBit d).toNat < 2^D.K := by
    rw [← canonical D (fun j => j.testBit d) i]
    exact word_bound _
  have r := run_call_1_1 g κ H (op := ⟨WideDigit,WideDigit.tm⟩)
    (ps := ["K",1,bit]) (env := env) (r0 := ptr "B") (r := cell dst)
    (p0 := pt "x" 1 "K") (Y := fun _ => [(i.testBit d).toNat]) rfl rfl hb le_rfl
    (by rw [hp]; exact List.forall_mem_singleton.mpr (hi.trans_le D.q_le)) rfl
    (by intro cs; rw [hp]; exact congrArg (fun n => [[n]]) hbit)
    ha hg (by intro cs; dsimp only [env]; rw [index]; exact hn)
    (by intro cs; simpa [Size.eval,hk'] using hw)
  have hz : WideDigit.randAt (pvOf κ env ["K",1,bit]) = 0 := rfl
  rw [r, hz, hc, LawfulFailure.pure_eq, pure_bind]
  dsimp only [env]
  rw [index]
  rfl

def words (d L : ℕ) := (List.range L).map fun i => (i.testBit d).toNat

private theorem append_word (arr : Array ℕ) (d i : ℕ) :
    wr (wr arr 0 (words d i)) i [(i.testBit d).toNat] = wr arr 0 (words d (i+1)) := by
  have h (u v : List ℕ) : wr (wr arr 0 u) u.length v = wr arr 0 (u ++ v) := by
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, List.toList_toArray,
      List.take_left, List.length_append]
    rw [← List.drop_drop (j := u.length) (i := v.length) (l := u ++ arr.toList.drop u.length),
      List.drop_left, List.drop_drop]
  simpa [words, List.range_succ] using h (words d i) [(i.testBit d).toNat]

private theorem loop {body : Node} {I : ℕ → Store → Prop}
    (hl : len.eval κ e = L) (init : I 0 a)
    (step : ∀ j < L, ∀ v, I j v →
      ∃ w, (Node.run g κ H body (bindVar e "c" j) v : m Store) = pure w ∧ I (j+1) w) :
    ∃ t, (Node.run g κ H (.loop "c" len body) e a : m Store) = pure t ∧ I L t := by
  rw [Node.run_loop, hl]
  clear hl
  induction L with
  | zero => exact ⟨a, by simp only [List.range_zero, List.foldlM_nil, LawfulFailure.pure_eq], init⟩
  | succ j ih =>
    obtain ⟨v,rv,hv⟩ := ih fun k hk => step k (by omega)
    obtain ⟨w,rw',hw⟩ := step j (by omega) v hv
    exact ⟨w, by simp only [List.range_succ, List.foldlM_append, rv, LawfulFailure.pure_eq,
      pure_bind, List.foldlM_cons, rw', List.foldlM_nil, bind_pure], hw⟩

structure Output (a t : Store) (dst : String) (arr : Array ℕ) (d L : ℕ) : Prop where
  frame : ∀ b, b ≠ "B" → b ≠ dst → t.lookup b = a.lookup b
  cursor : t.lookup "B" = some #[L]
  data : t.lookup dst = some (wr arr 0 (words d L))

theorem run {counter : Array ℕ} (hc : H.coins 0 = pure []) (hk : e "K" = D.K)
    (gb : g.buffer? "B" = some ⟨"B",szB,"K"⟩) (go : g.buffer? dst = some ⟨dst,sz,"K"⟩)
    (hu : a.lookup "U" = some #[1]) (hb : a.lookup "B" = some counter)
    (hs : counter.size = 1) (ha : a.lookup dst = some arr) (hf : L ≤ arr.size)
    (hB : dst ≠ "B") (hU : dst ≠ "U")
    (hl : len.eval κ e = L) (hq : L < D.q) (hd : ∀ i < L, bit.eval κ (bindVar e "c" i) = d) :
    ∃ t, (Node.run g κ H (generate dst len bit) e a : m Store) = pure t ∧ Output a t dst arr d L := by
  have one : (1 : ZMod D.q).val = 1 := by
    simpa [mask] using canonical D (fun _ => true) 0
  have unit : a.lookup "U" = some #[(1 : ZMod D.q).val] := by rw [one,hu]
  have start := arithmetic (κ := κ) hc hk gb (altGood_sub D) unit unit hb hs
  simp only [sub_self, ZMod.val_zero] at start
  let init := a.put "B" #[0]
  have base : Output a init dst arr d 0 := by
    refine ⟨fun b h _ => lookup_put_ne' _ _ _ _ h,
      lookup_put_self' _ _ _ (by rw [hb]; rfl), ?_⟩
    rw [show init.lookup dst = a.lookup dst from lookup_put_ne' _ _ _ _ hB, ha]
    simp [words, wr]
  suffices h : ∃ t, (Node.run g κ H (.loop "c" len (step dst bit)) e init : m Store) = pure t ∧
      Output a t dst arr d L by
    obtain ⟨t,ht,out⟩ := h
    refine ⟨t, ?_, out⟩
    simp only [generate, sub, Node.run_seq, Node.runAll_cons, start, LawfulFailure.pure_eq,
      pure_bind, Node.runAll_nil, bind_pure]
    simpa only [LawfulFailure.pure_eq] using ht
  refine loop (I := fun j v => Output a v dst arr d j) hl base ?_
  intro j hj v hv
  have hjq := hj.trans hq
  let xs := wr arr 0 (words d j)
  have hn : j < xs.size := by
    unfold xs
    rw [size_wr _ _ _ (by simp [words]; omega)]
    omega
  have r := extract hc hk go hv.cursor hv.data (hd j hj) hjq hn
  rw [append_word] at r
  let w := v.put dst (wr arr 0 (words d (j+1)))
  have wu : w.lookup "U" = some #[(1 : ZMod D.q).val] := by
    unfold w
    rw [lookup_put_ne' _ _ _ _ (Ne.symm hU), hv.frame _ (by decide) (Ne.symm hU), unit]
  have wb : w.lookup "B" = some #[(j : ZMod D.q).val] := by
    unfold w
    rw [lookup_put_ne' _ _ _ _ (Ne.symm hB), hv.cursor, ZMod.val_natCast, Nat.mod_eq_of_lt hjq]
  have hk' : bindVar e "c" j "K" = D.K := by simp [bindVar,hk]
  have inc := arithmetic (κ := κ) hc hk' gb (altGood_add D) wb wu wb rfl
  rw [← Nat.cast_succ, ZMod.val_natCast, Nat.mod_eq_of_lt (show j+1 < D.q by omega)] at inc
  refine ⟨w.put "B" #[j+1], ?_, ?_, lookup_put_self' _ _ _ (by rw [wb]; rfl), ?_⟩
  · simp only [step, add, Node.run_seq, Node.runAll_cons, r, LawfulFailure.pure_eq, pure_bind,
      Node.runAll_nil, bind_pure]
    simpa only [LawfulFailure.pure_eq] using inc
  · intro b h1 h2
    unfold w
    rw [lookup_put_ne' _ _ _ _ h1, lookup_put_ne' _ _ _ _ h2, hv.frame b h1 h2]
  · rw [lookup_put_ne' _ _ _ _ hB]
    exact lookup_put_self' _ _ _ (by rw [hv.data]; rfl)

/-- The very same valid implementation whose work is checked above. -/
theorem standalone (S d κ : ℕ) (hc : H.coins 0 = pure [])
    (hu : a.lookup "U" = some #[1]) (hb : a.lookup "B" = some #[0])
    (ha : a.lookup "Dg" = some arr) (hs : arr.size = (Cost.length S).evalK κ) :
    ∃ t, (Node.run (Cost.program S d) κ H Cost.scan ((Cost.program S d).sizeEnv κ) a : m Store) =
        pure t ∧ t.lookup "Dg" = some (words d ((Cost.length S).evalK κ)).toArray ∧
      t.lookup "B" = some #[(Cost.length S).evalK κ] ∧
      ∀ b, b ≠ "B" → b ≠ "Dg" → t.lookup b = a.lookup b := by
  obtain ⟨t, hr, ht⟩ := run (g := Cost.program S d) (κ := κ) (D := dims S κ)
    (e := (Cost.program S d).sizeEnv κ) (szB := 1) (sz := "len") (dst := "Dg")
    (len := "len") (bit := "d") (d := d) hc rfl rfl rfl hu hb rfl ha hs.ge
    (by decide) (by decide) rfl (Cost.room S κ) (fun _ _ => rfl)
  exact ⟨t,hr,ht.data.trans (by rw [wr_all _ _ (by simp [words, hs])]),ht.cursor,ht.frame⟩

theorem fixed (D : Dims) (R d κ : ℕ) (hc : H.coins 0 = pure []) (hq : 2^R < D.q)
    (hu : a.lookup "U" = some #[1]) (hb : a.lookup "B" = some #[0])
    (ha : a.lookup "Dg" = some arr) (hs : arr.size = 2^R) :
    let impl := Cost.fixed D.K R d
    ∃ t, (Node.run impl κ H Cost.scan (impl.sizeEnv κ) a : m Store) = pure t ∧
      t.lookup "Dg" = some (words d (2^R)).toArray ∧ t.lookup "B" = some #[2^R] ∧
      ∀ b, b ≠ "B" → b ≠ "Dg" → t.lookup b = a.lookup b := by
  intro impl
  obtain ⟨t, hr, ht⟩ := run (g := impl) (κ := κ) (D := D)
    (e := impl.sizeEnv κ) (szB := 1) (sz := "len") (dst := "Dg")
    (len := "len") (bit := "d") (d := d) hc rfl rfl rfl hu hb rfl ha hs.ge
    (by decide) (by decide) rfl hq (fun _ _ => rfl)
  exact ⟨t,hr,ht.data.trans (by rw [wr_all _ _ (by simp [words, hs])]),ht.cursor,ht.frame⟩

end Direct

/-! ### Pointwise control logic

All three gates allow the destination to alias either input. AND and OR
select one of the original words. XOR extracts bit zero from the sum
(which is at most two and therefore below q). No unit or temporary is needed.
-/

namespace Gate

def eval : Gate → Bool → Bool → Bool
  | .both, x, y => x && y
  | .either, x, y => x || y
  | .parity, x, y => xor x y

private theorem parity_digit (D : Dims) (x y : Bool) :
    (slice 1 0 ((x.toNat : ZMod D.q) + y.toNat).val : ZMod D.q) = (xor x y).toNat := by
  have h : x.toNat + y.toNat < D.q := by
    have hq : 3 ≤ D.q := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) D.hK
      unfold Dims.q
      omega
    cases x <;> cases y <;> exact lt_of_lt_of_le (by decide) hq
  rw [← Nat.cast_add, digit h]
  cases x <;> cases y <;> rfl

variable {x y z : String} {f g : ℕ → Bool}

private theorem cell_run (op : Gate) (hk : e "K" = D.K)
    (hz : i < cap D p z) (hx : i < cap D p x) (hy : i < cap D p y)
    (vx : s x i = mask D f i) (vy : s y i = mask D g i) :
    Runs D κ p (bindVar e "c" i) (op.instruction z x y) s
      (put s z i (mask D (fun j => op.eval (f j) (g j)) i)) := by
  have hk' : bindVar e "c" i "K" = D.K := by simp [bindVar, hk]
  have hz' := fits (κ := κ) (e := e) hz
  have hx' := fits (κ := κ) (e := e) hx
  have hy' := fits (κ := κ) (e := e) hy
  have h1 : (1 : ZMod D.q) ≠ 0 := by
    intro h
    have := canonical D (fun _ => true) 0
    simp [mask,h] at this
  cases op with
  | both =>
    have r := Runs.sel (s := s) hz' hx' hy' hx'
    rw [write, read, read, vx, vy] at r
    cases h : f i <;> simpa [instruction, mask, h, h1, eval] using r
  | either =>
    have r := Runs.sel (s := s) hz' hx' hx' hy'
    rw [write, read, read, vx, vy] at r
    cases h : f i <;> simpa [instruction, mask, h, h1, eval] using r
  | parity =>
    have r := Runs.add (s := s) hk' hz' hx' hy'
    rw [write, read, read, vx, vy] at r
    let u := mask D f i + mask D g i
    have r' := Runs.bit (s := put s z i u) (i := 0) hk' hz' hz'
    rw [write, read, show put s z i u z i = u by simp [put], overwrite] at r'
    change Runs _ _ _ _ _ _ (put s z i (slice 1 0 ((f i).toNat + (↑(g i).toNat : ZMod D.q)).val)) at r'
    rw [parity_digit] at r'
    exact .cons r (.cons r' .nil)

theorem run (op : Gate) (hk : e "K" = D.K) (hl : len.eval κ e = L)
    (hz : L ≤ cap D p z) (hx : L ≤ cap D p x) (hy : L ≤ cap D p y)
    (vx : Has (s x) 0 L (mask D f)) (vy : Has (s y) 0 L (mask D g)) :
    ∃ t, Runs D κ p e (op.combine z x y len) s t ∧ Preserves s t [z] ∧
      Has (t z) 0 L (mask D fun i => op.eval (f i) (g i)) ∧ Inside (s z) (t z) 0 L := by
  let out := mask D fun i => op.eval (f i) (g i)
  let I := fun j (t : Bank D) => Preserves s t [z] ∧ Has (t z) 0 j out ∧ Inside (s z) (t z) 0 j
  refine Runs.loop_inv (I := I) hl ⟨fun _ _ => rfl, fun _ hi => by omega, Inside.refl _ _ _⟩ ?_
  rintro j hj v ⟨frame,past,rest⟩
  have orig (b : String) : v b j = s b j := by
    by_cases he : b = z
    · subst b; exact rest j (by omega)
    · rw [frame b (by simp [he])]
  have xf : v x j = mask D f j := (orig x).trans (by simpa using vx j hj)
  have yg : v y j = mask D g j := (orig y).trans (by simpa using vy j hj)
  refine ⟨_, cell_run op hk (hj.trans_le hz) (hj.trans_le hx) (hj.trans_le hy) xf yg,
    frame.again (put_frame _ _ _ _), ?_, ?_⟩
  · intro i hi
    by_cases he : i = j
    · simp [out, put, he]
    · simpa [put, he, out] using past i (by omega)
  · intro i hi
    simp [put, show i ≠ j by omega, rest i (by omega)]

def node (op : Gate) := op.combine "Z" "X" "Y" "len"

def program (S : ℕ) (op : Gate) : Implementation where
  name := "Boolean scan"
  sizes := [("K", width S), ("len", Cost.length S)]
  buffers := [⟨"X","len","K"⟩, ⟨"Y","len","K"⟩, ⟨"Z","len","K"⟩]
  algorithms := [⟨"Combine", ["X","Y"], ["Z"], op.node⟩]

set_option maxRecDepth 10000

theorem valid (S : ℕ) (op : Gate) : (op.program S).Valid := by
  cases op <;> run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

def expanded (K L : Size) : Gate → Size
  | .both | .either => L * ((K+K+K+K) + moves K 4)
  | .parity => L * (((K+(K+K+K))+((K+1+(0+1*0))+(K+K))) + moves K 5)

theorem work_expanded (S : ℕ) (op : Gate) :
    op.node.work (op.program S) = op.expanded (width S) (Cost.length S) := by
  cases op <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S κ : ℕ) (op : Gate) :
    (op.node.work (op.program S)).evalK κ = (Cost.length S).evalK κ *
      (match op with
       | .both | .either => 12 * (width S).evalK κ + 1
       | .parity => 17 * (width S).evalK κ + 2) := by
  rw [work_expanded]
  cases op <;> simp only [expanded, moves, Size.evalK, Size.eval] <;> ring

theorem work_order (S : ℕ) (op : Gate) :
    IsTheta (op.node.work (op.program S)).evalK ⟨3,2⟩ := by
  rw [work_expanded]
  apply Size.order_sound
  cases op <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

end Gate

/-! ### Streaming consecutive bits

Initialize Q once by forward recurrence, keeping a sentinel at Q[L].
After each round Dg holds the plane just extracted, and Q holds the
quotient for the next round. A caller can consume Dg between rounds.
-/
namespace Stream

def peel : Node := .seq [
  low (cell "Dg") (cell "Q"),
  sub (cell "Q") (cell "Q") (cell "Dg"),
  half (cell "Q") (cell "Q")]

def round (len : Size) := Node.loop "c" len peel

def generate (len bit : Size) := Node.seq [
  init len, .loop "bp" (bit + 1) (round len)]

def quotient (D : Dims) (d : ℕ) : Mem D := fun i => ↑(i / 2^d : ℕ)

theorem init_run (hk : e "K" = D.K) (hu : s "U" 0 = 1) (hl : len.eval κ e = L)
    (hf : L < cap D p "Q") :
    ∃ t, Runs D κ p e (init len) s t ∧ Preserves s t ["Q"] ∧
      Has (t "Q") 0 (L+1) (quotient D 0) := by
  have u : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have r := Runs.sub (s := s) hk (local_fits (b := "Q") (by decide)) u u
  rw [sub_self] at r
  let I := fun j (v : Bank D) => Preserves s v ["Q"] ∧ Has (v "Q") 0 (j+1) (quotient D 0)
  have h0 : I 0 (put s "Q" 0 0) := by
    refine ⟨put_frame _ _ _ _, fun i hi => ?_⟩
    simp [show i = 0 by omega, put, quotient]
  suffices h : ∃ t, Runs D κ p e (.loop "c" len (add (cell "Q" "c" 1) (cell "Q") (ptr "U")))
      (put s "Q" 0 0) t ∧ I L t by
    obtain ⟨t,ht,ht'⟩ := h
    exact ⟨t,.cons r (.cons ht .nil),ht'⟩
  refine Runs.loop_inv (I := I) hl h0 ?_
  rintro j hj v ⟨frame,data⟩
  have hk' : bindVar e "c" j "K" = D.K := by simp [bindVar,hk]
  have hidx : (cell "Q" "c" 1).idx.eval κ (bindVar e "c" j) = j+1 := by
    simp [cell, Index.eval, Size.eval, bindVar, Nat.add_comm]
  have hfit : FitsRef D κ p (bindVar e "c" j) (cell "Q" "c" 1) := by
    unfold FitsRef
    rw [hidx]
    exact ⟨show j+1 < cap D p "Q" by omega, by decide⟩
  have ha := Runs.add (s := v) hk' hfit (fits (hj.trans hf))
    (local_fits (b := "U") (by decide))
  have hv : v "Q" j = j := by simpa [quotient] using data j (by omega)
  have hvu : v "U" 0 = 1 := by rw [frame _ (by decide), hu]
  rw [read, hv, show get v κ (bindVar e "c" j) (ptr "U") = 1 from hvu, ← Nat.cast_succ] at ha
  unfold Stripes.set at ha
  rw [hidx] at ha
  refine ⟨_,ha,frame.again (put_frame _ _ _ _),?_⟩
  intro i hi
  by_cases he : i = j+1
  · simp [cell, put, he, quotient]
  · simpa [cell, put, he] using data i (by omega)

private theorem peel_run (hk : e "K" = D.K)
    (hq : i < cap D p "Q") (hd : i < cap D p "Dg")
    (hi : i < D.q) (hv : s "Q" i = quotient D d i) :
    Runs D κ p (bindVar e "c" i) peel s
      (put (put s "Dg" i (plane D d i)) "Q" i (quotient D (d+1) i)) := by
  have hk' : bindVar e "c" i "K" = D.K := by simp [bindVar,hk]
  have q := fits (κ := κ) (e := e) hq
  have b := fits (κ := κ) (e := e) hd
  let n := i / 2^d
  have hn : n < D.q := (Nat.div_le_self _ _).trans_lt hi
  have hdigit : (slice 1 0 (s "Q" i).val : ZMod D.q) = plane D d i := by
    rw [hv, quotient, digit hn, plane, mask, Nat.testBit_div_two_pow]
    simp [plane, mask]
  have he : (2 : ZMod D.q)^(D.K-1) * (s "Q" i - plane D d i) = quotient D (d+1) i := by
    rw [← hdigit, hv, quotient, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
    simp only [slice, mul_zero, pow_zero, Nat.div_one, pow_one]
    rw [half_even, quotient, pow_succ, Nat.div_div_eq_div_mul]
  let v := put s "Dg" i (plane D d i)
  let w := put v "Q" i (s "Q" i - plane D d i)
  have r := Runs.bit (s := s) (i := 0) hk' b q
  rw [write, read, show Size.eval κ (bindVar e "c" i) 0 = 0 from rfl, hdigit] at r
  have rs : Runs D κ p (bindVar e "c" i) (sub (cell "Q") (cell "Q") (cell "Dg")) v w := by
    simpa [write, read, w, v, put] using Runs.sub (s := v) hk' q q b
  have rh := Runs.half (s := w) hk' q q
  rw [write, read, show w "Q" i = s "Q" i - plane D d i by simp [w,put], he] at rh
  unfold w at rh
  rw [overwrite] at rh
  exact .cons r (.cons rs (.cons rh .nil))

theorem round_run (hk : e "K" = D.K) (hl : len.eval κ e = L)
    (hf : L ≤ cap D p "Q") (hb : L ≤ cap D p "Dg") (hq : L < D.q)
    (hv : Has (s "Q") 0 L (quotient D d)) :
    ∃ t, Runs D κ p e (round len) s t ∧ Preserves s t ["Q","Dg"] ∧
      Has (t "Dg") 0 L (plane D d) ∧ Has (t "Q") 0 L (quotient D (d+1)) ∧
      (∀ b i, L ≤ i → t b i = s b i) := by
  let I := fun k (v : Bank D) => Preserves s v ["Q","Dg"] ∧
    Has (v "Dg") 0 k (plane D d) ∧ Has (v "Q") 0 k (quotient D (d+1)) ∧
    (∀ b i, k ≤ i → v b i = s b i)
  refine Runs.loop_inv (I := I) hl ⟨fun _ _ => rfl, fun _ h => by omega,
    fun _ h => by omega, fun _ _ _ => rfl⟩ ?_
  rintro j hj v ⟨frame,dg,q,rest⟩
  have hvj : v "Q" j = quotient D d j := by rw [rest _ _ le_rfl]; simpa using hv j hj
  refine ⟨_, peel_run hk (hj.trans_le hf) (hj.trans_le hb) (hj.trans hq) hvj, ?_, ?_, ?_, ?_⟩
  · intro b h
    have h' := frame b h
    simp at h
    simp [put,h.1,h.2,h']
  · intro i hi
    by_cases he : i = j
    · simp [he, put]
    · simpa [he, put] using dg i (by omega)
  · intro i hi
    by_cases he : i = j
    · simp [he, put]
    · simpa [he, put] using q i (by omega)
  · intro b i hi
    by_cases h : b = "Q"
    · subst b; simp [put, show i ≠ j by omega, rest _ i (by omega)]
    by_cases h' : b = "Dg"
    · subst b; simp [put, show i ≠ j by omega, rest _ i (by omega)]
    simp [put,h,h',rest _ i (by omega)]

theorem run (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hl : len.eval κ e = L) (hl' : ∀ j ≤ d, len.eval κ (bindVar e "bp" j) = L)
    (hd : bit.eval κ e = d) (hf : L < cap D p "Q") (hb : L ≤ cap D p "Dg") (hq : L < D.q) :
    ∃ t, Runs D κ p e (generate len bit) s t ∧ Preserves s t ["Q","Dg"] ∧
      Has (t "Dg") 0 L (plane D d) ∧ Has (t "Q") 0 L (quotient D (d+1)) := by
  obtain ⟨v,r,frame,data⟩ := init_run hk hu hl hf
  let I := fun j (w : Bank D) => Preserves s w ["Q","Dg"] ∧ Has (w "Q") 0 L (quotient D j) ∧
    (0 < j → Has (w "Dg") 0 L (plane D (j-1)))
  have h0 : I 0 v := ⟨frame.more (by simp), fun i hi => data i (by omega), by simp⟩
  have hn : (bit+1).eval κ e = d+1 := by simp [Size.eval,hd]
  suffices h : ∃ t, Runs D κ p e (.loop "bp" (bit+1) (round len)) v t ∧ I (d+1) t by
    obtain ⟨t,ht,fr,q,dg⟩ := h
    exact ⟨t,.cons r (.cons ht .nil),fr,dg (by omega),q⟩
  refine Runs.loop_inv (I := I) hn h0 ?_
  rintro j hj w ⟨fr,q,_⟩
  obtain ⟨t,ht,fr',dg,q',_⟩ := round_run (by simp [bindVar,hk]) (hl' j (by omega)) hf.le hb hq q
  exact ⟨t,ht,fr.again fr',q',fun _ => dg⟩

def scan := generate "len" "d"

def program (S d : ℕ) : Implementation where
  name := "Consecutive address bits"
  sizes := [("K", width S), ("len", Cost.length S), ("d", .const d)]
  buffers := [⟨"U",1,"K"⟩, ⟨"Q",.add "len" 1,"K"⟩, ⟨"Dg","len","K"⟩]
  algorithms := [⟨"Consecutive", ["U"], ["Dg","Q"], scan⟩]

set_option maxRecDepth 10000

theorem valid (S d : ℕ) : (program S d).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

def expanded (K L j : Size) : Size :=
  let ar := K+(K+K+K)
  let dig := (K+1+(0+1*0))+(K+K)
  (ar + L*(ar+moves K 2)) + (j+1)*(L*((dig+(ar+ar))+moves K 8)+1)

theorem work_expanded (S d : ℕ) :
    scan.work (program S d) = expanded (width S) (Cost.length S) (.const d) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S d κ : ℕ) :
    let K := (width S).evalK κ
    let L := (Cost.length S).evalK κ
    (scan.work (program S d)).evalK κ = 4*K + L*(8*K+1) + (d+1)*(L*(27*K+2)+1) := by
  rw [work_expanded]
  simp only [expanded, moves, Size.evalK, Size.eval]
  ring

end Stream

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.BitPlanes
