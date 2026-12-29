import PE.ExpLUT.RunStripeExecute

/-!
# The circuit boundary of a packed column

A contiguous block at x1[56] contains both factors. The output block at
x1[52] receives the product in its first slot. No live ring is overwritten.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

theorem rb_disjoint (b : RB) : b.name ∉ scratchNames := by cases b <;> decide

def storeX (D : Dims) (σ : RB → ℕ → Rg D) (f : Mem D) :=
  Function.update σ RB.x1 (Schoolbook.pack D f)

def PackSpec : Prop :=
  ∀ {D : Dims} {a : Plan} {s : Bank D} {b : String} (h : b ∈ ["PX","PY","PZ"]),
    bytes a s b = (rlist D.N D.K 8 (Schoolbook.pack D (s b))).toArray

def ImportSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {s : Bank D} {v : Store}
    {σ : RB → ℕ → Rg D} {f : Mem D} {b : String} {base : ℕ}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → Ready p D e → b ∈ ["PX","PY"] → base ≤ 56 →
    Stored a s v → Rep D κ v (storeX D σ f) →
    let t := Function.update s b (fun i => f (base * D.N + i))
    ∃ w, (Node.run (explutCircuit S) κ H (toLocal b base) e v : m Store) = pure w ∧
      Stored a t w ∧ Frame v w

def UnitSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {a : Plan} {e : Env} {s : Bank D} {v : Store}
    {σ : RB → ℕ → Rg D}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → e "K" = D.K → Stored a s v → Rep D κ v σ →
    σ .one 0 = 1 →
    ∃ w, (Node.run (explutCircuit S) κ H toUnit e v : m Store) = pure w ∧
      Stored a (put s "U" 0 1) w ∧ Frame v w

def ExportSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {s : Bank D} {v : Store}
    {σ : RB → ℕ → Rg D} {f : Mem D}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, Ready p D e → Stored a s v → Rep D κ v (storeX D σ f) →
    ∃ w g, (Node.run (explutCircuit S) κ H toOuter e v : m Store) = pure w ∧
      Rep D κ w (storeX D σ g) ∧ Has g (52*D.N) (8*D.N) (s "PZ") ∧
      g (60*D.N) = f (60*D.N) ∧ ∀ b, b ≠ "x1" → w.lookup b = v.lookup b

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
