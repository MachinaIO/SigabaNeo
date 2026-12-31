import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Register-preserving steps for the control flow of the forward transform kernel

`PtxSym.Block.straight` returns only the registers its caller lists. The control
flow of `ntt_forward_kernel` runs between the loads of a thread and its stores, so
every register below 246 that the caller holds must survive it. The steps below
keep an arbitrary tail `ρ` of such registers.

`exec` runs ALU instructions on a prefix of known registers. Each instruction is
executed by `Compiled.aluStep`, hence by the PTX transition with its definedness
check. `evalAny` extends `PtxSym.Block.eval` to every operation whose model value
is specified and fits a register, so it covers `and.b16`, `setp.ne.s16`,
`cvt.u16.u32` and `not.b32`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {pc pc₁ pc' : ℕ} {ρ σ σ₁ τ : SymRegs} {C : List PInstr}

/-! ## Lookups in a list with an arbitrary tail -/

theorem look_append_some {A B : SymRegs} {r : ℕ} {v : UInt64} (h : look A r = some v) :
    look (A ++ B) r = some v := by
  induction A with
  | nil => cases h
  | cons x A ih =>
    obtain ⟨a,w⟩ := x
    rw [List.cons_append]
    unfold look at h ⊢
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact ih h
    · exact h

theorem look_append_none {A B : SymRegs} {r : ℕ} (h : look A r = none) :
    look (A ++ B) r = look B r := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨a,w⟩ := x
    rw [List.cons_append]
    unfold look at h
    rw [look]
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact ih h
    · cases h

theorem look_lt {n r : ℕ} {v : UInt64} (hρ : ∀ x ∈ ρ, x.1 < n) (h : look ρ r = some v) :
    r < n := by
  induction ρ with
  | nil => cases h
  | cons x ρ ih =>
    obtain ⟨a,w⟩ := x
    unfold look at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy)) h
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      exact hρ (a,w) List.mem_cons_self

theorem look_ge {n r : ℕ} {v : UInt64} (hρ : ∀ x ∈ ρ, n ≤ x.1) (h : look ρ r = some v) :
    n ≤ r := by
  induction ρ with
  | nil => cases h
  | cons x ρ ih =>
    obtain ⟨a,w⟩ := x
    unfold look at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy)) h
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      exact hρ (a,w) List.mem_cons_self

/-- Every register of `X` is either a temporary of the control flow or listed in `Y`. -/
def covered (X Y : SymRegs) : Bool :=
  X.all fun x => decide (246 ≤ x.1) || (look Y x.1).isSome

theorem look_covered {X Y : SymRegs} {r : ℕ} (hk : covered X Y = true) (hr : r < 246)
    (hY : look Y r = none) : look X r = none := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨a,w⟩ := x
    unfold covered at hk ih
    rw [List.all_cons,Bool.and_eq_true] at hk
    unfold look
    cases hb : Nat.beq a r
    · exact ih hk.2
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      have h := hk.1
      rw [hY,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h | h
      · omega
      · cases h

/-- A list `Y` of registers that `X` holds remains valid in front of the caller's
registers, provided that `X` shadows none of them. -/
theorem keep {X Y : SymRegs} (hρ : ∀ x ∈ ρ, x.1 < 246) (hk : covered X Y = true)
    (hl : Live X Y) : ∀ r v, look (Y ++ ρ) r = some v → look (X ++ ρ) r = some v := by
  intro r v h
  cases hy : look Y r with
  | some w =>
    rw [look_append_some hy] at h
    cases h
    exact look_append_some (hl.sub r _ hy)
  | none =>
    rw [look_append_none hy] at h
    rw [look_append_none (look_covered hk (look_lt hρ h) hy)]
    exact h

/-! ## ALU instructions -/

/-- `PtxSym.Block.eval`, and otherwise the value of the model when it is specified. -/
def evalAny (o : AluOp) (xs : List UInt64) : Option UInt64 :=
  match eval o xs with
  | some v => some v
  | none =>
    if (o.unspec (xs.map UInt64.toNat)).isNone = true ∧ xs.length = o.arity ∧
        o.apply (xs.map UInt64.toNat) < 2^64 then
      some (u (o.apply (xs.map UInt64.toNat)))
    else none

theorem evalAny_ok {o : AluOp} {xs : List UInt64} {v : UInt64} (h : evalAny o xs = some v) :
    o.apply (xs.map UInt64.toNat) = v.toNat ∧ o.unspec (xs.map UInt64.toNat) = none ∧
      xs.length = o.arity := by
  unfold evalAny at h
  split at h
  · rename_i w hw
    cases h
    exact eval_ok hw
  · split at h
    · rename_i hc
      cases h
      exact ⟨(toNat_ofNat_lt hc.2.2).symm,Option.isNone_iff_eq_none.mp hc.1,hc.2.1⟩
    · cases h

/-- The register written by one ALU instruction and its value. -/
def step1 (σ : SymRegs) : PInstr → Option (ℕ × UInt64)
  | (none,.alu o d as) => ((sources σ as).bind (evalAny o)).map fun v => (d,v)
  | _ => none

/-- The registers `W` grow in front of the untouched registers `ρ`. -/
def exec : List PInstr → SymRegs → SymRegs → Option SymRegs
  | [], W, _ => some W
  | i::is, W, ρ => (step1 (W ++ ρ) i).bind fun x => exec is (x::W) ρ

theorem step1_ok {s : Thread} {i : PInstr} {x : ℕ × UInt64} (h : Abs s pc σ)
    (hw : (P.env t).window = 0) (hi : (P.env t).code[pc]? = some i)
    (he : step1 σ i = some x) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) (x::σ) := by
  unfold step1 at he
  split at he
  · rename_i o d as
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨xs,hs,ho⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨val,unspec,arity⟩ := evalAny_ok ho
    obtain ⟨vals,len⟩ := sources_ok h hw hs
    exact aluStep h rfl hi (len.trans arity) _ vals unspec v val
  · cases he

theorem exec_ok {is : List PInstr} : ∀ {s : Thread} {pc : ℕ} {W W' : SymRegs},
    Abs s pc (W ++ ρ) → (P.env t).window = 0 →
    (∀ j (hj : j < is.length), (P.env t).code[pc+j]? = some is[j]) →
    exec is W ρ = some W' →
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+is.length) (W' ++ ρ) := by
  induction is with
  | nil =>
    intro s pc W W' h _ _ he
    cases he
    exact ⟨s,.nil s,h⟩
  | cons i is ih =>
    intro s pc W W' h hw hc he
    rw [exec] at he
    obtain ⟨x,hx,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨a,first,ha⟩ := step1_ok (R := R) (M := M) (N := N) h hw (hc 0 (by simp)) hx
    have rest : ∀ j (hj : j < is.length), (P.env t).code[pc+1+j]? = some is[j] := by
      intro j hj
      rw [show pc+1+j = pc+(j+1) by omega]
      exact hc (j+1) (Nat.succ_lt_succ hj)
    obtain ⟨z,more,hz⟩ := ih (W := x::W) ha hw rest hr
    rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
    exact ⟨z,first.before more,hz⟩

/-! ## Paths without memory access -/

/-- A lane at `pc` with registers `ρ` reaches `pc'` with registers `σ`. -/
def Go (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (pc : ℕ) (ρ : SymRegs)
    (pc' : ℕ) (σ : SymRegs) :=
  ∀ a : Thread, Abs a pc ρ → ∃ z, Lane P t R M N a z blank ∧ Abs z pc' σ

theorem Go.seq (first : Go P t R M N pc ρ pc₁ σ₁) (rest : Go P t R M N pc₁ σ₁ pc' σ) :
    Go P t R M N pc ρ pc' σ := by
  intro a ha
  obtain ⟨b,hb,hb'⟩ := first a ha
  obtain ⟨z,hz,hz'⟩ := rest b hb'
  exact ⟨z,hb.before hz,hz'⟩

/-- `n` ALU instructions from the registers `X`. The result `Y` lists the
registers that later code reads. -/
theorem Go.alu (hc : (P.env t).code = C) (hw : (P.env t).window = 0) (n : ℕ)
    (X Y : SymRegs) (hρ : ∀ x ∈ ρ, x.1 < 246)
    (len : ((C.drop pc).take n).length = n)
    (ok : (exec ((C.drop pc).take n) X ρ).isSome = true)
    (hk : covered ((exec ((C.drop pc).take n) X ρ).getD []) Y = true)
    (hl : Live ((exec ((C.drop pc).take n) X ρ).getD []) Y) :
    Go P t R M N pc (X ++ ρ) (pc+n) (Y ++ ρ) := by
  intro a ha
  obtain ⟨W,hW⟩ := Option.isSome_iff_exists.mp ok
  rw [hW,Option.getD_some] at hk hl
  obtain ⟨z,run,hz⟩ := exec_ok (R := R) (M := M) (N := N) ha hw (fun j hj => by
    rw [hc,List.getElem_take,List.getElem_drop]; exact List.getElem?_eq_getElem _) hW
  rw [len] at hz
  exact ⟨z,run,hz.sub (keep hρ hk hl)⟩

/-- Forget temporaries. -/
theorem Go.drop (X Y : SymRegs) (hρ : ∀ x ∈ ρ, x.1 < 246) (hk : covered X Y = true)
    (hl : Live X Y) : Go P t R M N pc (X ++ ρ) pc (Y ++ ρ) :=
  fun a ha => ⟨a,.nil a,ha.sub (keep hρ hk hl)⟩

theorem Go.fall (hc : (P.env t).code = C) {dest p : ℕ}
    (hi : C[pc]? = some (some (p,true),.bra dest)) (hr : look ρ p = some 0) :
    Go P t R M N pc ρ (pc+1) ρ :=
  fun _ ha => Block.fall ha hc hi hr

theorem Go.taken (hc : (P.env t).code = C) {dest p : ℕ} {v : UInt64}
    (hi : C[pc]? = some (some (p,true),.bra dest)) (hr : look ρ p = some v) (hv : v ≠ 0) :
    Go P t R M N pc ρ dest ρ :=
  fun _ ha => Block.taken ha hc hi hr hv

theorem Go.skip (hc : (P.env t).code = C) {dest : ℕ} (hi : C[pc]? = some (none,.bra dest)) :
    Go P t R M N pc ρ dest ρ :=
  fun _ ha => Block.branch ha hc hi rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
