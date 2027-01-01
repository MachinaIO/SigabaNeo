import SigabaNeoStd.Lattices.PKE.Regev.Spec
import SigabaNeoStd.Circuit.Ops.Words

/-! # Sizes, buffers and sample bounds of the Regev circuit -/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit Cslib
open Regev.Math (Zq Vec Mat Cipher Coins unif errors dim width rows noise)

/-! ### Sizes -/

/-- The bit length of `n` is `⌈log₂ (n + 1)⌉`. -/
theorem size_eq_clog (n : ℕ) : Nat.size n = Nat.clog 2 (n + 1) := by
  have key : ∀ m, Nat.size n ≤ m ↔ Nat.clog 2 (n + 1) ≤ m := fun m => by
    rw [Nat.size_le, Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

theorem width_eq (κ : ℕ) : width κ = 20 + 6 * Nat.clog 2 (κ + 2) := by
  rw [BitPKE.width, size_eq_clog]

/-! ### The circuit -/

section Circuit

variable (κ : ℕ)

@[simp] theorem env_d : regev.sizeEnv κ "d" = dim κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, dim]; ring
@[simp] theorem env_K : regev.sizeEnv κ "K" = width κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, width_eq]
@[simp] theorem env_m : regev.sizeEnv κ "m" = rows κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, rows, width_eq, dim]; ring
@[simp] theorem env_eta : regev.sizeEnv κ "eta" = noise κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, noise]
@[simp] theorem env_P : regev.sizeEnv κ "P" = κ + rows κ * width κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, rows, width_eq, dim]; ring
@[simp] theorem env_S : regev.sizeEnv κ "S" = dim κ * width κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, width_eq, dim]; ring
@[simp] theorem env_C : regev.sizeEnv κ "C" = dim κ * width κ + width κ := by
  simp [Implementation.sizeEnv, regev, regevRaw, Size.eval, width_eq, dim]; ring

/-- The buffers of the circuit. -/
theorem regev_buffers : regev.buffers =
    [⟨"gin", .add (.mul 2 .kappa) 1, 1⟩,
     ⟨"ein", .add (.add (.mul 2 .kappa) (.mul 2 "P")) 5, 1⟩,
     ⟨"din", .add (.add (.add (.mul 2 .kappa) (.mul 2 "S")) (.mul 2 "C")) 3, 1⟩,
     ⟨"kout", .add (.add (.mul 2 "P") (.mul 2 "S")) 2, 1⟩,
     ⟨"eout", .add (.mul 2 "C") 1, 1⟩,
     ⟨"dout", 3, 1⟩,
     ⟨"seed", .kappa, 1⟩,
     ⟨"A", .mul "m" "d", "K"⟩,
     ⟨"s", "d", "K"⟩, ⟨"u", "d", "K"⟩,
     ⟨"e", "m", "K"⟩, ⟨"b", "m", "K"⟩,
     ⟨"v", 1, "K"⟩,
     ⟨"r", "m", 1⟩,
     ⟨"mu", 1, 1⟩,
     ⟨"pk", "P", 1⟩, ⟨"sk", "S", 1⟩, ⟨"ct", "C", 1⟩] := rfl

theorem regev_sizes : regev.sizes =
    [("d", .mul (.mul (.add .kappa 1) (.add .kappa 1)) (.add .kappa 1)),
     ("K", .add 20 (.mul 6 (.clog2 (.add .kappa 2)))),
     ("m", .add (.add (.mul (.add "d" 1) "K") .kappa) 8),
     ("eta", .add .kappa 1), ("P", .add .kappa (.mul "m" "K")), ("S", .mul "d" "K"),
     ("C", .add (.mul "d" "K") "K")] := rfl

@[simp] theorem buffer?_eq (b : String) : regev.buffer? b = regev.buffers.find? (·.name == b) := rfl

section Shapes

/-- The shapes read the declared expressions in the environment of the named sizes. -/
private theorem shapes_eq' (impl : Implementation) (κ : ℕ) (bufs : List String) :
    Program.shapes impl κ bufs = bufs.map fun b =>
      ((((impl.buffer? b).map (fun x : Buffer => x.length)).getD 0).eval κ (impl.sizeEnv κ),
        (((impl.buffer? b).map (fun x : Buffer => x.width)).getD 0).eval κ (impl.sizeEnv κ)) := rfl

local macro "shape_tac" : tactic => `(tactic| (simp [shapes_eq', Implementation.sizeEnv, Implementation.lengthOf,
  Implementation.widthOf, Implementation.resolve, regev_buffers, regev_sizes, Size.subst1,
  Size.subst, Size.eval, rows, dim, width_eq]; try ring))

@[simp] theorem shapes_gin : Program.shapes regev κ ["gin"] = [(2 * κ + 1, 1)] := by shape_tac
@[simp] theorem shapes_ein :
    Program.shapes regev κ ["ein"] = [(2 * κ + 2 * (κ + rows κ * width κ) + 5, 1)] := by
  shape_tac
@[simp] theorem shapes_din : Program.shapes regev κ ["din"] =
    [(2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3, 1)] := by shape_tac
@[simp] theorem shapes_kout : Program.shapes regev κ ["kout"] =
    [(2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2, 1)] := by shape_tac
@[simp] theorem shapes_eout :
    Program.shapes regev κ ["eout"] = [(2 * (dim κ * width κ + width κ) + 1, 1)] := by shape_tac
@[simp] theorem shapes_dout : Program.shapes regev κ ["dout"] = [(3, 1)] := by shape_tac

end Shapes
/-- The body of key generation. -/
def kgBody : Node := .seq [
  .call ⟨Uniform, Uniform.tm⟩ [.kappa, 1] [] [{ buf := "seed" }],
  .oracle "0" [({ buf := "seed", idx := { base := 0 } }, .kappa)]
    [({ buf := "A", idx := { base := 0 } }, .mul "m" "d")],
  .call ⟨Uniform, Uniform.tm⟩ ["d", "K"] [] [{ buf := "s" }],
  .call ⟨CBD, CBD.tm⟩ ["m", "K", "eta"] [] [{ buf := "e" }],
  .call ⟨MatVec, MatVec.tm⟩ ["m", "d", "K"] [{ buf := "A" }, { buf := "s" }, { buf := "e" }]
    [{ buf := "b" }],
  .copy { buf := "pk", idx := { base := 0 } } { buf := "seed", idx := { base := 0 } } .kappa,
  .call ⟨Unpack, Unpack.tm⟩ ["m", "K"] [{ buf := "b" }] [{ buf := "pk", idx := { base := .kappa } }],
  .call ⟨Unpack, Unpack.tm⟩ ["d", "K"] [{ buf := "s" }] [{ buf := "sk" }],
  .call ⟨Frame, Frame.tm⟩ ["P"] [{ buf := "pk" }] [{ buf := "kout" }],
  .call ⟨Frame, Frame.tm⟩ ["S"] [{ buf := "sk" }]
    [{ buf := "kout", idx := { base := .add (.mul 2 "P") 1 } }]]

/-- The body of encryption. -/
def encBody : Node := .seq [
  .parallel "i" "P" (.copy { buf := "pk", idx := { base := 0, terms := [("i", 1)] } }
    { buf := "ein", idx := { base := .add (.mul 2 .kappa) 2, terms := [("i", 2)] } } 1),
  .copy { buf := "mu" } { buf := "ein", idx := { base := .add (.add (.mul 2 .kappa) (.mul 2 "P")) 3 } } 1,
  .call ⟨Pack, Pack.tm⟩ ["m", "K"] [{ buf := "pk", idx := { base := .kappa } }] [{ buf := "b" }],
  .oracle "0" [({ buf := "pk", idx := { base := 0 } }, .kappa)]
    [({ buf := "A", idx := { base := 0 } }, .mul "m" "d")],
  .call ⟨Uniform, Uniform.tm⟩ ["m", 1] [] [{ buf := "r" }],
  .call ⟨TMatVec, TMatVec.tm⟩ ["m", "d", "K"] [{ buf := "A" }, { buf := "r" }] [{ buf := "u" }],
  .call ⟨MaskDot, MaskDot.tm⟩ ["m", "K"] [{ buf := "b" }, { buf := "r" }, { buf := "mu" }]
    [{ buf := "v" }],
  .call ⟨Unpack, Unpack.tm⟩ ["d", "K"] [{ buf := "u" }] [{ buf := "ct" }],
  .call ⟨Unpack, Unpack.tm⟩ [1, "K"] [{ buf := "v" }] [{ buf := "ct", idx := { base := "S" } }],
  .call ⟨Frame, Frame.tm⟩ ["C"] [{ buf := "ct" }] [{ buf := "eout" }]]

/-- The body of decryption. -/
def decBody : Node := .seq [
  .parallel "i" "S" (.copy { buf := "sk", idx := { base := 0, terms := [("i", 1)] } }
    { buf := "din", idx := { base := .add (.mul 2 .kappa) 2, terms := [("i", 2)] } } 1),
  .parallel "i" "C" (.copy { buf := "ct", idx := { base := 0, terms := [("i", 1)] } }
    { buf := "din",
      idx := { base := .add (.add (.mul 2 .kappa) (.mul 2 "S")) 3, terms := [("i", 2)] } } 1),
  .call ⟨Pack, Pack.tm⟩ ["d", "K"] [{ buf := "sk" }] [{ buf := "s" }],
  .call ⟨Pack, Pack.tm⟩ ["d", "K"] [{ buf := "ct" }] [{ buf := "u" }],
  .call ⟨Pack, Pack.tm⟩ [1, "K"] [{ buf := "ct", idx := { base := "S" } }] [{ buf := "v" }],
  .call ⟨Decrypt, Decrypt.tm⟩ ["d", "K"] [{ buf := "s" }, { buf := "u" }, { buf := "v" }]
    [{ buf := "mu" }],
  .call ⟨Frame, Frame.tm⟩ [1] [{ buf := "mu" }] [{ buf := "dout" }]]

def kgAlg : Algorithm := ⟨"KeyGen", ["gin"], ["kout"], kgBody⟩
def encAlg : Algorithm := ⟨"Enc", ["ein"], ["eout"], encBody⟩
def decAlg : Algorithm := ⟨"Dec", ["din"], ["dout"], decBody⟩

@[simp] theorem algorithm?_keyGen : regev.algorithm? "KeyGen" = some kgAlg := rfl
@[simp] theorem algorithm?_enc : regev.algorithm? "Enc" = some encAlg := rfl
@[simp] theorem algorithm?_dec : regev.algorithm? "Dec" = some decAlg := rfl
@[simp] theorem body_keyGen : regev.body kgAlg = kgBody := rfl
@[simp] theorem body_enc : regev.body encAlg = encBody := rfl
@[simp] theorem body_dec : regev.body decAlg = decBody := rfl

end Circuit

/-! ### Bounds on samples -/

@[simp] theorem cbdValue_lt (w η : ℕ) (bs : List Bool) : cbdValue w η bs < 2 ^ w := by
  unfold cbdValue
  have h : (0 : ℤ) < 2 ^ w := by positivity
  have h1 := Int.emod_nonneg ((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) h.ne'
  have h2 := Int.emod_lt_of_pos ((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) h
  have h3 := Int.toNat_of_nonneg h1
  zify
  rw [h3]
  exact_mod_cast h2

@[simp] theorem forall_lt_map_mod {α : Type} (l : List α) (f : α → ℕ) (w : ℕ) :
    (∀ x ∈ l.map (fun i => f i % 2 ^ w), x < 2 ^ w) = True :=
  eq_true fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact mod_two_pow_lt _ _

@[simp] theorem forall_lt_map_cbd {α : Type} (l : List α) (g : α → List Bool) (w η : ℕ) :
    (∀ x ∈ l.map (fun i => cbdValue w η (g i)), x < 2 ^ w) = True :=
  eq_true fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact cbdValue_lt _ _ _

end SigabaNeo.Lattices.PKE.Regev
