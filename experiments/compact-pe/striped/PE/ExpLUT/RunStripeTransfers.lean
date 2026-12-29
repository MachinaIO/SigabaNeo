import PE.ExpLUT.RunStripeExecute

/-!
# The boundary between the two transforms

The blocks of x1 contain eight rings apiece. The transfer copies each input
block once and writes back the full output block once. Outside the temporary
bank the only target of a transfer is x1.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

theorem rb_disjoint (b : RB) : b.name ∉ scratchNames := by cases b <;> decide

def toLocal (b : String) (base : ℕ) : Node :=
  .copy (ptr b) ⟨RB.x1.name,ix base⟩ (.mul 8 "N")

def toUnit : Node := .copy (ptr "U") (ptr RB.one.name) 1
def toOuter : Node := .copy ⟨RB.x1.name,ix 24⟩ (ptr "PZ") (.mul 8 "N")

def storeX (D : Dims) (σ : RB → ℕ → Rg D) (f : Mem D) :=
  Function.update σ RB.x1 (Schoolbook.pack D f)

def PackSpec : Prop :=
  ∀ {D : Dims} {a : Plan} {s : Bank D} {b : String} (h : b ∈ ["PX","PY","PZ"]),
    bytes a s b = (rlist D.N D.K 8 (Schoolbook.pack D (s b))).toArray

def ImportSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {s : Bank D} {v : Store}
    {σ : RB → ℕ → Rg D} {f : Mem D} {b : String} {base : ℕ}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → Ready p D e → b ∈ ["PX","PY"] → base ≤ 16 →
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
      Rep D κ w (storeX D σ g) ∧ Has g (24*D.N) (8*D.N) (s "PZ") ∧
      g (60*D.N) = f (60*D.N) ∧ ∀ b, b ≠ "x1" → w.lookup b = v.lookup b

def beforePoint (u : Units) : List Node :=
  [instr u .sub (ix 60) (ix 60) (ix 60)] ++
  load u 56 ++ [pass u false 0 8] ++ load u 57 ++ [pass u false 0 16]

def afterPoint (u : Units) : List Node :=
  [pass u true 24 8, wipe u 52 (.mul 3 "N"),scatter u,reduce3 u,normalize u]

def InverseSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {u : Units} {f : Mem D} {v : Rows D},
    Ready p D e → GridHas p f (24 * D.N) v → f (60 * D.N) = 0 →
    ∃ g, Steps D κ u e (afterPoint u) f g ∧ Has g (52 * D.N) D.N
      (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
        fold3 D.N (spread p (trans p true v)) i)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
