import ExpLUT.FlowRegisters

/-! Conditional register availability along the bounded sampler's success edges. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- If the predicate is present with this polarity, the witness must be initialized.
    Restricting a rule to a closed interval permits register reuse elsewhere. -/
structure Rule where
  key : Reg
  nonzero : Bool
  witness : Reg
  start : Nat := 0
  stop : Nat := 65536
  deriving DecidableEq, Repr

abbrev Facts := List Rule

def Rule.on (r : Rule) (i : Nat) : Bool := r.start ≤ i && i ≤ r.stop

def Rule.holds (r : Rule) (s : S) (i : Nat) : Prop :=
  r.on i → ∀ v, s.regs r.key = some v → (v != 0) = r.nonzero → Has s r.witness

def Sound (rs : Facts) (s : S) (pc : Nat) : Prop :=
  ∀ r ∈ rs, r.holds s pc

def hasRule (rs : Facts) (i : Nat) (k : Reg) (nz : Bool) (d : Reg) : Bool :=
  rs.any (fun r => r.on i && r.key == k && r.nonzero == nz && r.witness == d)

def gift (rs : Facts) (i : Nat) (g : Guard Reg) : Nat :=
  match g with
  | none => 0
  | some (k,p) => mask (rs.filterMap fun r =>
      if r.on i && r.key == k && r.nonzero == !p then some r.witness else none)

/-- The fall-through edge is taken precisely when the guard fails.
    Only this edge may use these additional initialized registers. -/
theorem Sound.fall {rs : Facts} {s : S} {i : Nat} {g : Guard Reg}
    (h : Sound rs s i) (e : E) (hg : g.eval e s = some false) : Good s (gift rs i g) := by
  cases g with
  | none => exact Good.zero s
  | some g =>
    obtain ⟨k,p⟩ := g
    cases hk : s.regs k with
    | none => simp [Guard.eval, TState.val, hk] at hg
    | some v =>
      have hv : (v != 0) = !p := by
        simp only [Guard.eval, TState.val, hk, Option.map_some, Option.some.injEq] at hg
        cases p <;> cases hh : (v != 0) <;> simp [hh] at hg ⊢
      induction rs with
      | nil => exact Good.zero s
      | cons r rs ih =>
        specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
        by_cases act : r.on i && r.key == k && r.nonzero == !p
        · change (_ && _ && _) = true at act
          simp only [gift, List.filterMap_cons, act, ↓reduceIte, mask, Good.or, Good.single]
          refine ⟨?_,ih⟩
          simp only [Bool.and_eq_true,beq_iff_eq] at act
          apply h r (by simp) act.1.1 v
          · rwa [act.1.2]
          · rw [hv,act.2]
        · simpa only [gift, List.filterMap_cons, ite_eq_right act] using ih

theorem Sound.use {rs : Facts} {s : S} {i : Nat} {k d : Reg} {v : Nat} {nz : Bool}
    (h : Sound rs s i) (ok : hasRule rs i k nz d)
    (hk : s.regs k = some v) (hv : (v != 0) = nz) : Has s d := by
  simp only [hasRule,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨r,hr,⟨⟨ho,rfl⟩,rfl⟩,rfl⟩ := ok
  exact h r hr ho v hk hv

def inheritOK (rs : Facts) (i j : Nat) : Bool :=
  rs.all (fun r => !r.on j || r.on i)

theorem Sound.go {rs : Facts} {s : S} {i j : Nat} (h : Sound rs s i) (c : inheritOK rs i j) :
    Sound rs s j := by
  intro r hr hj
  have a := List.all_eq_true.mp c r hr
  exact h r hr (by simpa [hj] using a)

def loadOK (rs : Facts) (ds : List Reg) : Bool :=
  rs.all (fun r => decide (r.key ∉ ds))

theorem Has.write {s : S} {d : Reg} (h : Has s d) (r : Reg) (v : Nat) :
    Has (s.set r v) d := by
  by_cases hr : d = r
  · exact ⟨v, by simp [TState.set,hr]⟩
  · simpa [Has,TState.set,hr] using h

theorem Sound.loaded {rs : Facts} {s : S} {i : Nat} (h : Sound rs s i)
    (ds : List Reg) (cs : List (Val × Nat)) (ok : loadOK rs ds) :
    Sound rs (load s ds cs) i := by
  induction ds generalizing s cs with
  | nil => exact h
  | cons d ds ih =>
    cases cs with
    | nil => exact h
    | cons c cs =>
      simp [loadOK] at ok
      refine ih (s := s.set d c.2) ?_ cs ?_
      · intro r hr hi v hv hn
        have ne : r.key ≠ d := (ok r hr).1
        exact (h r hr hi v (by simpa [TState.set, ne] using hv) hn).write _ _
      · simpa [loadOK] using (show ∀ r ∈ rs, r.key ∉ ds from fun r hr => (ok r hr).2)

/-- A successful sampler draw can carry a pair of conditional definitions across
    a join. Track a constant, a copy, or a comparison to zero on a 16-bit flag. -/
def emits (rs : Facts) (i : Nat) (r : Rule) (op : AluOp) (xs : List (Src Reg)) : Bool :=
  match op, xs with
  | .mov, [.imm n] => (n != 0) != r.nonzero
  | .mov, [.reg k] => hasRule rs i k r.nonzero r.witness
  | .setp .eq 16 true, [.reg k,.imm 0] => !r.nonzero && hasRule rs i k true r.witness
  | _,_ => false

def assignOK (rs : Facts) (i a : Nat) (d : Reg) (op : AluOp) (xs : List (Src Reg)) : Bool :=
  rs.all fun r => !r.on (i+1) || a.testBit r.witness || d == r.witness ||
    (if d == r.key then emits rs i r op xs else r.on i)

theorem Sound.emitted {rs : Facts} {s : S} {i : Nat} {r : Rule} {op : AluOp}
    {xs : List (Src Reg)} {vs : List Nat} (h : Sound rs s i) (e : E)
    (c : emits rs i r op xs) (hv : xs.mapM (s.val e) = some vs)
    (ht : (op.apply vs != 0) = r.nonzero) : Has s r.witness := by
  unfold emits at c
  split at c
  · rename_i n
    have v : [n] = vs := Option.some.inj hv
    subst vs
    change (n != 0) = _ at ht
    simp [ht] at c
  · rename_i k
    cases hk : s.regs k <;> simp [TState.val,hk] at hv
    subst vs
    exact h.use c hk ht
  · rename_i k
    cases hk : s.regs k with
    | none => simp [TState.val, hk] at hv
    | some v =>
      simp [TState.val, hk] at hv
      subst vs
      obtain ⟨hz,ck⟩ := Bool.and_eq_true_iff.mp c
      apply h.use ck hk
      by_cases hv : v = 0
      · subst v
        have hh : r.nonzero = true := ht.symm
        simp [hh] at hz
      · simp [hv]
  · contradiction

theorem Sound.assign {rs : Facts} {s : S} {i a : Nat} {op : AluOp}
    {xs : List (Src Reg)} {vs : List Nat} {d : Reg}
    (h : Sound rs s i) (e : E) (ha : Good s a)
    (c : assignOK rs i a d op xs) (hv : xs.mapM (s.val e) = some vs) :
    Sound rs (s.set d (op.apply vs)) (i+1) := by
  intro r hr hr' v he ht
  have hc := List.all_eq_true.mp c r hr
  simp only [hr', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with (ha' | hd) | hc
  · exact (ha r.witness ha').write _ _
  · exact ⟨op.apply vs, by simp [TState.set, hd]⟩
  · split at hc
    · rename_i hd
      simp [TState.set,hd] at he
      subst v
      exact (h.emitted e hc hv ht).write _ _
    · rename_i hd
      exact (h r hr hc v (by simpa [TState.set,Ne.symm hd] using he) ht).write _ _

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Sound.fall
#print axioms Flow.Sound.use
#print axioms Flow.Sound.go
#print axioms Flow.Has.write
#print axioms Flow.Sound.loaded
#print axioms Flow.Sound.emitted
#print axioms Flow.Sound.assign
end ExpLUT
