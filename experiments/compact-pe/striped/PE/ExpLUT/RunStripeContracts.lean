import PE.ExpLUT.RunStripeRules

/-!
# Contracts for the two nested convolution passes

The local postconditions include the untouched banks. In particular,
every transformation preserves the original outer arrays until the
coefficient result is returned to its own slot.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s t : Bank D}

theorem span_pos (p : Plan) : 0 < span p := by
  have := p.B_pos
  have := p.hd
  have := p.T_pos
  unfold span Plan.P Plan.M Plan.m
  positivity

theorem T_le_span (p : Plan) : p.T ≤ span p := by
  have := p.B_pos
  have := p.hd
  exact Nat.le_mul_of_pos_left _ (by unfold Plan.P Plan.M Plan.m; positivity)

theorem Params.bind (h : Params D p e) (i : String) (j : ℕ)
    (hi : i ∉ ["K","F","T","lgF","lgT","n"]) : Params D p (bindVar e i j) := by
  simp at hi
  rcases hi with ⟨a,b,c,d,f,g⟩
  constructor <;> simp [bindVar, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm f, Ne.symm g,
    a,b,c,d,f,g,h.k,h.f,h.t,h.lg,h.lt,h.n,h.width]

def headNodes : List Node :=
  match Grid.tick with | .seq xs => xs.take 2 | _ => []
def tailNodes : List Node :=
  match Grid.tick with | .seq xs => xs.drop 2 | _ => []

theorem tick_eq : Grid.tick = .seq (headNodes ++ tailNodes) := rfl

theorem Runs.append {xs ys : List Node} {u : Bank D} (hx : Runs D κ p e (.seq xs) s t)
    (hy : Runs D κ p e (.seq ys) t u) : Runs D κ p e (.seq (xs++ys)) s u := by
  induction xs generalizing s with
  | nil => cases hx; exact hy
  | cons _ _ ih =>
    cases hx with
    | cons ha hb => exact Runs.cons ha (ih hb)

/-- After filling the pulse train and staging all lanes. -/
structure Started (p : Plan) (s t : Bank D) : Prop where
  frame : Preserves s t ["O","B","H","R","Q","V","L","A"]
  zero : t "O" 0 = 0
  pulse : ∀ j < span p + p.T, t "H" j = if j % p.T = 0 then 1 else 0
  queue : ∀ j < span p + p.T, t "Q" j =
    if j < span p then s "X" j + (bias p.T : ZMod D.q) else 0
  live : ∀ j < p.T, t "L" j = t "Q" j
  leading : ∀ j < p.T, t "R" j = 0
  right : ∀ j < 2 * span p, t "R" (p.T+j) = if j < span p then s "Y" j else 0
  scale : ∀ j < 2 * span p, t "V" j = if j < span p then s "Y" j else 0
  acc : ∀ j < 2 * span p, t "A" j = 0

def StartSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}, Params D p e →
    s "U" 0 = 1 → ∃ t, Runs D κ p e Grid.start s t ∧ Started p s t

def marker (e : Env) (s : Bank D) := s "H" (1 + e "r")

structure Loaded (p : Plan) (e : Env) (s t : Bank D) : Prop where
  frame : Preserves s t ["L","Dg","Q"]
  live : ∀ j < p.T, t "L" j = if marker e s = 0 then
    (↑((s "L" j).val / 2) : ZMod D.q) else s "Q" (p.T+j)
  digit : ∀ j < p.T, t "Dg" j = (↑((s "L" j).val % 2) : ZMod D.q) - marker e s
  queue : ∀ j < span p, t "Q" j = if marker e s = 0 then s "Q" j else s "Q" (p.T+j)
  tail : ∀ j, span p ≤ j → t "Q" j = s "Q" j

def LoadSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}, Params D p e →
    e "r" < span p → ∃ t, Runs D κ p e (.seq headNodes) s t ∧ Loaded p e s t

structure Foldup (p : Plan) (e : Env) (s t : Bank D) : Prop where
  frame : Preserves s t ["Dg","digitBit","V","A","J","R"]
  acc : ∀ j < 2 * span p, t "A" j = s "A" j + s "Dg" (j % p.T) * s "V" j
  scale : ∀ j < 2 * span p, t "V" j =
    if marker e s = 0 then s "V" j + s "V" j else s "R" j
  base : ∀ j < 2 * span p, t "R" (p.T+j) =
    if marker e s = 0 then s "R" (p.T+j) else s "R" j
  leading : ∀ j < p.T, t "R" j = s "R" j

def FoldSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}, Params D p e →
    e "r" < span p → (∀ j < p.T, zabs (s "Dg" j) ≤ 16) →
    ∃ t, Runs D κ p e (.seq tailNodes) s t ∧ Foldup p e s t

def zext (p : Plan) (v : Mem D) : Mem D := fun i => if i < span p then v i else 0

def SlideSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} (b : Bool) (dst src a : String),
    Params D p e → s "O" 0 = 0 → (s a 0).val < span p →
    dst ∈ localNames → src ∈ localNames → a ∈ localNames →
    dst ∉ ["O","tmp","test",a] → a ∉ ["tmp","test"] →
    ∃ t, Runs D κ p e (Slots.slide b dst src a) s t ∧ Preserves s t [dst,"tmp","test"] ∧
      ∀ j < span p, t dst j = slideAt b (s a 0).val (zext (D := D) p (s src)) j

structure Configured (p : Plan) (s t : Bank D) : Prop where
  frame : Preserves s t ["O","ones","period","mid","block","stride","outside","high","tail","tmp","test"]
  zero : t "O" 0 = 0
  period : t "period" 0 = p.P
  mid : t "mid" 0 = p.M
  block : t "block" 0 = p.m
  stride : t "stride" 0 = p.step
  outside : ∀ j < span p, t "outside" j = if j < p.P then 0 else 1
  high : ∀ j < span p, t "high" j = if j < p.M then 0 else 1
  tail : ∀ j < span p, t "tail" j = if j < p.m then 0 else 1

def ConfigSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}, Params D p e →
    s "U" 0 = 1 → ∃ t, Runs D κ p e Slots.setup s t ∧ Configured p s t

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
