import PE.ExpLUT.RunEncDefs
import PE.ExpLUT.RunSimBase
import PE.ExpLUT.RunStepHead

/-!
# Running `enc`: buffers of ring elements

The buffers of ring elements of `enc` hold the canonical coefficients of ring elements (`rlist`).
Here a buffer is followed as a function `ℕ → Rg D` (`Rep`: every buffer `b : RB` holds
`rlist (len b) (σ b)`), a read of `c` elements at `o` is `σ b (o + ·)` (`take_drop_rlist`) and a
write is `upd` (`wr_rlist`).

* `rcall0`, `rcall1`, `rcall2`, `rcopy`: a sampler, a call with one or two ring inputs, a copy;
* `meaning_*`: the meanings of the Components of `enc` on such inputs;
* `run_*`: one lemma per Component, in the form `Out` (the run is `pure s'` with `Rep s' σ'`, and the
  other buffers are kept); `ex_out` chains them, `ex_loop` runs a loop with an invariant.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

/-! ### Lists of ring elements -/

section Lists

theorem rlist_congr {N K n : ℕ} {f g : ℕ → RR N K} (h : ∀ r < n, f r = g r) :
    rlist N K n f = rlist N K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rlist, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
      at ih ⊢
    rw [ih fun r hr => h r (by omega), h n (by omega)]

theorem rlist_add (N K a b : ℕ) (f : ℕ → RR N K) :
    rlist N K (a + b) f = rlist N K a f ++ rlist N K b (fun r => f (a + r)) := by
  simp only [rlist, List.range_add, List.flatMap_append, List.flatMap_map]

theorem take_drop_rlist {N K L o c : ℕ} (f : ℕ → RR N K) (h : o + c ≤ L) :
    ((rlist N K L f).drop (o * N)).take (c * N) = rlist N K c (fun r => f (o + r)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc, rlist_add, rlist_add, List.drop_left' (by simp), List.take_left' (by simp)]

theorem upd_lt {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : r < o) : upd f o n g r = f r := by
  simp only [upd]; rw [if_neg (by omega)]

theorem upd_ge {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : o + n ≤ r) : upd f o n g r = f r := by
  simp only [upd]; rw [if_neg (by omega)]

theorem upd_mid {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : r < n) : upd f o n g (o + r) = g r := by
  simp only [upd]; rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem wr_rlist {N K L o n : ℕ} (f g : ℕ → RR N K) (h : o + n ≤ L) :
    wr (rlist N K L f).toArray (o * N) (rlist N K n g) = (rlist N K L (upd f o n g)).toArray := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc, rlist_add, rlist_add, rlist_add N K o (n + d), rlist_add N K n d,
    ← List.append_assoc, ← List.append_assoc]
  rw [wr_mid _ _ _ _ _ (by simp) (by simp)]
  congr 2
  · congr 1
    · exact rlist_congr fun r hr => (upd_lt hr).symm
    · exact rlist_congr fun r hr => (upd_mid hr).symm
  · exact rlist_congr fun r _ => by rw [← Nat.add_assoc]; exact (upd_ge (by omega)).symm

@[simp] theorem length_rlistE (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N :=
  length_rlist_sf N K n f

theorem rlist_one (N K : ℕ) (a : RR N K) : rcoefs N K a = rlist N K 1 (fun _ => a) := by
  simp [rlist]

theorem rcoefs_zero (N K : ℕ) : rcoefs N K 0 = List.replicate N 0 := by
  simp [rcoefs, List.ofFn_const]

theorem rlist_zero (N K L : ℕ) : rlist N K L (fun _ => 0) = List.replicate (L * N) 0 := by
  induction L with
  | zero => simp [rlist]
  | succ L ih =>
    rw [rlist_add, ih, ← rlist_one, rcoefs_zero, ← List.replicate_add, Nat.succ_mul]

variable (D : Dims)

theorem relems_rlist {n r : ℕ} (f : ℕ → Rg D) (h : r < n) :
    relems D.N D.K (rlist D.N D.K n f) r = f r := by
  rw [rlist_eq, relems_flatMap, List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem sampleCoefs_eq (n c : ℕ) (f : List Bool → ZMod D.q) (cs : List Bool) :
    sampleCoefs D.N D.K n c f cs =
      rlist D.N D.K n (fun r => Samplers.ringOf D c f (Samplers.block (D.N * c) cs r)) := by
  induction n with
  | zero => simp [sampleCoefs, rlist]
  | succ n ih =>
    simp only [sampleCoefs] at ih ⊢
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, rlist_add]
    congr 1
    simp only [rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_zero, rcoefs, List.map_map]
    rw [← ofFn_eq_range]
    congr 1
    funext j
    simp only [Function.comp_apply, Samplers.ringOf, Negacyclic.coeffs_ofCoeffs]
    rw [block_block c D.N cs n j j.isLt, Nat.mul_comm n D.N]

theorem rlist_D_lt {n : ℕ} (f : ℕ → Rg D) : ∀ y ∈ rlist D.N D.K n f, y < 2 ^ D.K :=
  rlist_lt_sf _ _ _ _

end Lists

/-! ### The buffers of ring elements -/

/-- The buffers of ring elements that `enc` uses. -/
inductive RB | mpk | one | sv | ct | sB | sw | g2 | x1 | Gc | VA | big | big2 | Cm | r1 | acc
  deriving DecidableEq

/-- The name of a buffer. -/
def RB.name : RB → String
  | .mpk => "mpk" | .one => "one" | .sv => "sv" | .ct => "ct" | .sB => "sB" | .sw => "sw"
  | .g2 => "g2" | .x1 => "x1" | .Gc => "Gc" | .VA => "VA" | .big => "big" | .big2 => "big2"
  | .Cm => "Cm" | .r1 => "r1" | .acc => "acc"

/-- The number of ring elements of a buffer. -/
def RB.len (D : Dims) (κ : ℕ) : RB → ℕ
  | .mpk => P D κ | .one => 1 | .sv => 2 | .ct => Cc D κ | .sB => BC D | .sw => 2
  | .g2 => C2 D | .x1 => C2 D | .Gc => M4 D | .VA => G4 D | .big => CD D | .big2 => CD D
  | .Cm => M4 D | .r1 => 1 | .acc => 1

/-- The length of a buffer in the circuit. -/
def RB.sz : RB → Size
  | .mpk => .mul "P" "N" | .one => "N" | .sv => .mul 2 "N" | .ct => .mul "Cc" "N"
  | .sB => .mul "BC" "N" | .sw => .mul 2 "N" | .g2 => .mul "C2" "N" | .x1 => .mul "C2" "N"
  | .Gc => .mul "M4" "N" | .VA => .mul "G4" "N" | .big => .mul "CD" "N" | .big2 => .mul "CD" "N"
  | .Cm => .mul "M4" "N" | .r1 => "N" | .acc => "N"

theorem RB.buffer (S : ℕ) (b : RB) : (explutCircuit S).buffer? b.name = some ⟨b.name, b.sz, "K"⟩ := by
  cases b <;> rfl

theorem RB.name_inj {a b : RB} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [RB.name] at h)

variable (D : Dims) (κ : ℕ)

/-- **The buffers of ring elements hold `σ`.** -/
def Rep (s : Store) (σ : RB → ℕ → Rg D) : Prop :=
  ∀ b : RB, s.lookup b.name = some (rlist D.N D.K (b.len D κ) (σ b)).toArray

variable {D κ}

theorem rep_put {s : Store} {σ : RB → ℕ → Rg D} (h : Rep D κ s σ) (b : RB) (f : ℕ → Rg D) :
    Rep D κ (s.put b.name (rlist D.N D.K (b.len D κ) f).toArray) (Function.update σ b f) := by
  intro b'
  by_cases hb : b' = b
  · subst hb
    rw [lookup_put_self' _ _ _ (by rw [h b']; rfl), Function.update_self]
  · rw [lookup_put_ne' _ _ _ _ (fun e => hb (RB.name_inj e)), Function.update_of_ne hb]
    exact h b'

theorem rep_congr {s : Store} {σ τ : RB → ℕ → Rg D} (h : Rep D κ s σ)
    (h' : ∀ b, ∀ r < b.len D κ, σ b r = τ b r) : Rep D κ s τ := by
  intro b
  rw [h b, rlist_congr (h' b)]

/-- Writing a whole buffer. -/
theorem rep_full {s : Store} {σ : RB → ℕ → Rg D} {b : RB} {g : ℕ → Rg D}
    (h : Rep D κ s (Function.update σ b (upd (σ b) 0 (b.len D κ) g))) :
    Rep D κ s (Function.update σ b g) := by
  refine rep_congr h fun b' r hr => ?_
  by_cases hb : b' = b
  · subst hb
    simp only [Function.update_self]
    have := upd_mid (f := σ b') (g := g) (o := 0) hr
    rwa [Nat.zero_add] at this
  · simp only [Function.update_of_ne hb]

theorem lookup_put_ring {s : Store} (b : RB) (a : Array ℕ) {x : String} (hx : ∀ b : RB, b.name ≠ x) :
    (s.put b.name a).lookup x = s.lookup x :=
  lookup_put_ne' _ _ _ _ (fun e => hx b e.symm)

/-! ### Generic calls -/

section Calls

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem size_rb (L : ℕ) (f : ℕ → Rg D) : (rlist D.N D.K L f).toArray.size = L * D.N := by simp

theorem le_size {i o c L : ℕ} (f : ℕ → Rg D) (hi : i = o * D.N) (hb : o + c ≤ L) :
    i + c * D.N ≤ (rlist D.N D.K L f).toArray.size := by
  rw [size_rb, hi, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hb

include hH0 in
/-- **A call with two ring inputs and one ring output.** -/
theorem rcall2 {op : Op} {ps : List Size} {env : String → ℕ} {b0 b1 bo : RB} {i0 i1 io : Index}
    {p0 p1 : Port} {o0 o1 oo c0 c1 n : ℕ} {g : ℕ → Rg D} {s : Store} {σ : RB → ℕ → Rg D}
    (hrep : Rep D κ s σ)
    (hin : op.component.inputs = [p0, p1]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (pvOf κ env ps)) = c0 * D.N)
    (hw0 : p0.width.eval 0 (op.component.env (pvOf κ env ps)) = D.K)
    (hc1 : p1.count.eval 0 (op.component.env (pvOf κ env ps)) = c1 * D.N)
    (hw1 : p1.width.eval 0 (op.component.env (pvOf κ env ps)) = D.K)
    (hreq : ∀ xs, op.component.require (pvOf κ env ps) xs = true)
    (hrand : op.component.randAt (pvOf κ env ps) = 0)
    (hmean : ∀ cs, op.component.meaning (pvOf κ env ps)
      [rlist D.N D.K c0 (fun r => σ b0 (o0 + r)), rlist D.N D.K c1 (fun r => σ b1 (o1 + r))] cs =
        [rlist D.N D.K n g])
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + c0 ≤ b0.len D κ)
    (hi1 : i1.eval κ env = o1 * D.N) (hb1 : o1 + c1 ≤ b1.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ) (hK : env "K" = D.K) :
    Node.run (explutCircuit S) κ H (.call op ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env s =
      pure (s.put bo.name (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray) := by
  have hr0 : ((rlist D.N D.K (b0.len D κ) (σ b0)).toArray.toList.drop
      (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env)).take
      (p0.count.eval 0 (op.component.env (pvOf κ env ps))) = rlist D.N D.K c0 (fun r => σ b0 (o0 + r)) := by
    simp only [List.toList_toArray]
    rw [show (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env) = o0 * D.N from hi0, hc0]
    exact take_drop_rlist _ hb0
  have hr1 : ((rlist D.N D.K (b1.len D κ) (σ b1)).toArray.toList.drop
      (({ buf := b1.name, idx := i1 } : Ref).idx.eval κ env)).take
      (p1.count.eval 0 (op.component.env (pvOf κ env ps))) = rlist D.N D.K c1 (fun r => σ b1 (o1 + r)) := by
    simp only [List.toList_toArray]
    rw [show (({ buf := b1.name, idx := i1 } : Ref).idx.eval κ env) = o1 * D.N from hi1, hc1]
    exact take_drop_rlist _ hb1
  have := run_call_2_1 (explutCircuit S) κ H (op := op) (ps := ps) (r0 := { buf := b0.name, idx := i0 })
    (r1 := { buf := b1.name, idx := i1 }) (r := { buf := bo.name, idx := io }) (s := s) (env := env)
    (p0 := p0) (p1 := p1) (Y := fun _ => rlist D.N D.K n g)
    (a0 := (rlist D.N D.K (b0.len D κ) (σ b0)).toArray) (a1 := (rlist D.N D.K (b1.len D κ) (σ b1)).toArray)
    (a := (rlist D.N D.K (bo.len D κ) (σ bo)).toArray) (b := ⟨bo.name, bo.sz, "K"⟩) hin hout (hrep b0)
    (by rw [hc0]; exact le_size _ hi0 hb0)
    (by rw [hr0, hw0]; exact rlist_D_lt D _) (hrep b1)
    (by rw [hc1]; exact le_size _ hi1 hb1)
    (by rw [hr1, hw1]; exact rlist_D_lt D _) (hreq _)
    (fun cs => by rw [hr0, hr1]; exact hmean cs) (hrep bo) (RB.buffer S bo)
    (fun cs => by rw [length_rlistE]; exact le_size _ hio hbo)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_D_lt D g y hy)
  have hw : wr (rlist D.N D.K (bo.len D κ) (σ bo)).toArray (io.eval κ env) (rlist D.N D.K n g) =
      (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray := by rw [hio]; exact wr_rlist _ _ hbo
  rw [this, hrand, hH0]
  simp only [LawfulFailure.pure_eq, pure_bind, hw]

include hH0 in
/-- **A call with one ring input and one ring output.** -/
theorem rcall1 {op : Op} {ps : List Size} {env : String → ℕ} {b0 bo : RB} {i0 io : Index}
    {p0 : Port} {o0 oo c0 n : ℕ} {g : ℕ → Rg D} {s : Store} {σ : RB → ℕ → Rg D}
    (hrep : Rep D κ s σ)
    (hin : op.component.inputs = [p0]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (pvOf κ env ps)) = c0 * D.N)
    (hw0 : p0.width.eval 0 (op.component.env (pvOf κ env ps)) = D.K)
    (hreq : ∀ xs, op.component.require (pvOf κ env ps) xs = true)
    (hrand : op.component.randAt (pvOf κ env ps) = 0)
    (hmean : ∀ cs, op.component.meaning (pvOf κ env ps) [rlist D.N D.K c0 (fun r => σ b0 (o0 + r))] cs =
        [rlist D.N D.K n g])
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + c0 ≤ b0.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ) (hK : env "K" = D.K) :
    Node.run (explutCircuit S) κ H (.call op ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env s =
      pure (s.put bo.name (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray) := by
  have hr0 : ((rlist D.N D.K (b0.len D κ) (σ b0)).toArray.toList.drop
      (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env)).take
      (p0.count.eval 0 (op.component.env (pvOf κ env ps))) = rlist D.N D.K c0 (fun r => σ b0 (o0 + r)) := by
    simp only [List.toList_toArray]
    rw [show (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env) = o0 * D.N from hi0, hc0]
    exact take_drop_rlist _ hb0
  have := run_call_1_1 (explutCircuit S) κ H (op := op) (ps := ps) (r0 := { buf := b0.name, idx := i0 })
    (r := { buf := bo.name, idx := io }) (s := s) (env := env)
    (p0 := p0) (Y := fun _ => rlist D.N D.K n g)
    (a0 := (rlist D.N D.K (b0.len D κ) (σ b0)).toArray)
    (a := (rlist D.N D.K (bo.len D κ) (σ bo)).toArray) (b := ⟨bo.name, bo.sz, "K"⟩) hin hout (hrep b0)
    (by rw [hc0]; exact le_size _ hi0 hb0)
    (by rw [hr0, hw0]; exact rlist_D_lt D _) (hreq _)
    (fun cs => by rw [hr0]; exact hmean cs) (hrep bo) (RB.buffer S bo)
    (fun cs => by rw [length_rlistE]; exact le_size _ hio hbo)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_D_lt D g y hy)
  have hw : wr (rlist D.N D.K (bo.len D κ) (σ bo)).toArray (io.eval κ env) (rlist D.N D.K n g) =
      (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray := by rw [hio]; exact wr_rlist _ _ hbo
  rw [this, hrand, hH0]
  simp only [LawfulFailure.pure_eq, pure_bind, hw]

include hH0 in
/-- **A call with one input of any buffer and one ring output.** -/
theorem rcall1x {op : Op} {ps : List Size} {env : String → ℕ} {bo : RB} {nm : String} {i0 io : Index}
    {p0 : Port} {oo n : ℕ} {g : ℕ → Rg D} {s : Store} {σ : RB → ℕ → Rg D} {a0 : Array ℕ}
    (hrep : Rep D κ s σ) (ha0 : s.lookup nm = some a0)
    (hin : op.component.inputs = [p0]) (hout : op.component.outputs.length = 1)
    (hi0 : i0.eval κ env + p0.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a0.size)
    (hw0 : ∀ x ∈ (a0.toList.drop (i0.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p0.width.eval 0 (op.component.env (pvOf κ env ps)))
    (hreq : ∀ xs, op.component.require (pvOf κ env ps) xs = true)
    (hrand : op.component.randAt (pvOf κ env ps) = 0)
    (hmean : ∀ cs, op.component.meaning (pvOf κ env ps)
      [(a0.toList.drop (i0.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps)))] cs =
        [rlist D.N D.K n g])
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ) (hK : env "K" = D.K) :
    Node.run (explutCircuit S) κ H (.call op ps [{ buf := nm, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env s =
      pure (s.put bo.name (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray) := by
  have := run_call_1_1 (explutCircuit S) κ H (op := op) (ps := ps) (r0 := { buf := nm, idx := i0 })
    (r := { buf := bo.name, idx := io }) (s := s) (env := env)
    (p0 := p0) (Y := fun _ => rlist D.N D.K n g) (a0 := a0)
    (a := (rlist D.N D.K (bo.len D κ) (σ bo)).toArray) (b := ⟨bo.name, bo.sz, "K"⟩) hin hout ha0
    hi0 hw0 (hreq _) hmean (hrep bo) (RB.buffer S bo)
    (fun cs => by rw [length_rlistE]; exact le_size _ hio hbo)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_D_lt D g y hy)
  have hw : wr (rlist D.N D.K (bo.len D κ) (σ bo)).toArray (io.eval κ env) (rlist D.N D.K n g) =
      (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n g)).toArray := by rw [hio]; exact wr_rlist _ _ hbo
  rw [this, hrand, hH0]
  simp only [LawfulFailure.pure_eq, pure_bind, hw]

/-- **A call without inputs (a sampler) and one ring output.** -/
theorem rcall0 {op : Op} {ps : List Size} {env : String → ℕ} {bo : RB} {io : Index}
    {oo n : ℕ} {g : List Bool → ℕ → Rg D} {s : Store} {σ : RB → ℕ → Rg D}
    (hrep : Rep D κ s σ) (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : op.component.require (pvOf κ env ps) [] = true)
    (hmean : ∀ cs, op.component.meaning (pvOf κ env ps) [] cs = [rlist D.N D.K n (g cs)])
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ) (hK : env "K" = D.K) :
    Node.run (explutCircuit S) κ H (.call op ps [] [{ buf := bo.name, idx := io }]) env s =
      H.coins (op.component.randAt (pvOf κ env ps)) >>= fun cs =>
        pure (s.put bo.name (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n (g cs))).toArray) := by
  have := run_call_0_1 (explutCircuit S) κ H (op := op) (ps := ps) (r := { buf := bo.name, idx := io })
    (s := s) (env := env) (Y := fun cs => rlist D.N D.K n (g cs))
    (a := (rlist D.N D.K (bo.len D κ) (σ bo)).toArray) (b := ⟨bo.name, bo.sz, "K"⟩) hin hout hreq
    hmean (hrep bo) (RB.buffer S bo)
    (fun cs => by rw [length_rlistE]; exact le_size _ hio hbo)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_D_lt D (g cs) y hy)
  rw [this]
  congr 1
  funext cs
  have hw : wr (rlist D.N D.K (bo.len D κ) (σ bo)).toArray (io.eval κ env) (rlist D.N D.K n (g cs)) =
      (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n (g cs))).toArray := by rw [hio]; exact wr_rlist _ _ hbo
  simp only [hw]

/-- **A copy between ring buffers.** -/
theorem rcopy {env : String → ℕ} {b0 bo : RB} {i0 io : Index} {c : Size} {o0 oo n : ℕ}
    {s : Store} {σ : RB → ℕ → Rg D} (hrep : Rep D κ s σ) (hc : c.eval κ env = n * D.N)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + n ≤ b0.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ) (hK : env "K" = D.K) :
    (Node.run (explutCircuit S) κ H (.copy { buf := bo.name, idx := io } { buf := b0.name, idx := i0 } c)
        env s : m Store) =
      pure (s.put bo.name (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n fun r => σ b0 (o0 + r))).toArray) := by
  have hr0 : ((rlist D.N D.K (b0.len D κ) (σ b0)).toArray.toList.drop
      (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env)).take (c.eval κ env) =
      rlist D.N D.K n (fun r => σ b0 (o0 + r)) := by
    simp only [List.toList_toArray]
    rw [show (({ buf := b0.name, idx := i0 } : Ref).idx.eval κ env) = o0 * D.N from hi0, hc]
    exact take_drop_rlist _ hb0
  have := run_copy (explutCircuit S) κ H (d := { buf := bo.name, idx := io })
    (src := { buf := b0.name, idx := i0 }) (c := c) (s := s) (env := env)
    (a0 := (rlist D.N D.K (b0.len D κ) (σ b0)).toArray)
    (a := (rlist D.N D.K (bo.len D κ) (σ bo)).toArray) (b := ⟨bo.name, bo.sz, "K"⟩) (hrep b0)
    (by rw [hc]; exact le_size _ hi0 hb0)
    (hrep bo) (RB.buffer S bo)
    (by rw [hc]; exact le_size _ hio hbo)
    (by rw [hr0]; simpa [Size.eval, hK] using rlist_D_lt D _)
  have hw : wr (rlist D.N D.K (bo.len D κ) (σ bo)).toArray (io.eval κ env)
      (rlist D.N D.K n fun r => σ b0 (o0 + r)) =
      (rlist D.N D.K (bo.len D κ) (upd (σ bo) oo n fun r => σ b0 (o0 + r))).toArray := by
    rw [hio]; exact wr_rlist _ _ hbo
  rw [this, hr0]
  simp only [hw]

end Calls

end AdvancedCryptography.ExpLUT.Arch.EncRun
