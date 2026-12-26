import SigabaNeoStd.Examples.Regev.Spec
import Std.Data.String.ToNat

/-!
# Generic facts for running the Regev graph

Lemmas used by `SigabaNeoStd.Examples.Regev.Run`, none of which depends on the implementations
of the IRs:

* the named sizes of `regev` (`Nat.size n = ⌈log₂ (n + 1)⌉`, `size_eq_clog`);
* bit strings: `chunks`, `unchunk`, `IR.bitsBE`, framing and the word ports of
  `SigabaNeo.Program`;
* arrays: the update made by `writeRef` and the elements read by `readRef`, as lists;
* laws: `Program.coins n` is a uniform vector of `n` bits (`eval_coins`).
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo SigabaNeo.DSL SigabaNeo.Graph Cslib
open RegevPKE (Zq Vec Mat Cipher Coins unif errors dim width rows noise)

/-! ### Sizes -/

/-- The bit length of `n` is `⌈log₂ (n + 1)⌉`. -/
theorem size_eq_clog (n : ℕ) : Nat.size n = Nat.clog 2 (n + 1) := by
  have key : ∀ m, Nat.size n ≤ m ↔ Nat.clog 2 (n + 1) ≤ m := fun m => by
    rw [Nat.size_le, Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

theorem width_eq (κ : ℕ) : width κ = 20 + 6 * Nat.clog 2 (κ + 2) := by
  rw [RegevPKE.width, size_eq_clog]

/-! ### The graph -/

section Graph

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

/-- The buffers of the graph. -/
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

end Graph

/-! ### Queries -/

/-- A query of a program, with its answer type `List Bool` stated without dependency, so that
`simp` can rewrite the query. -/
noncomputable def queryW {ops : ℕ} (q : Fin ops × List Bool) :
    ProbOracleComp (Program.Spec ops) (List Bool) :=
  ProbOracleComp.query (spec := Program.Spec ops) q

@[simp] theorem query_eq_queryW {ops : ℕ} (q : Fin ops × List Bool) :
    ProbOracleComp.query (spec := Program.Spec ops) q = queryW q := rfl

@[simp] theorem runWith_queryW {ops : ℕ} {σ : Type}
    (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (q : Fin ops × List Bool) (s : σ) :
    ProbOracleComp.runWith O (queryW q) s = O q s :=
  ProbOracleComp.runWith_query O q s

/-! ### Coins -/

@[simp] theorem coins_zero : Program.coins 0 = pure [] := rfl


/-- `n` fair coins are a uniform vector of `n` bits, read in order. -/
theorem eval_coins (n : ℕ) :
    ProbComp.eval (Program.coins n) = (unif (Fin n → Bool)).map List.ofFn := by
  induction n with
  | zero =>
    have h : (List.ofFn : (Fin 0 → Bool) → List Bool) = fun _ => [] := by
      funext v; simp
    rw [h, show (fun _ : Fin 0 → Bool => ([] : List Bool)) = Function.const _ [] from rfl,
      PMF.map_const]
    rfl
  | succ n ih =>
    have hc : Program.coins (n + 1) =
        ProbComp.uniform Bool >>= fun b => Program.coins n >>= fun bs => pure (b :: bs) := by
      simp [Program.coins, List.replicate_succ, List.mapM_cons]
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by simp
        right_inv := fun f => by simp }
    simp only [RegevPKE.unif] at ih ⊢
    rw [hc, ProbComp.eval_bind, ProbComp.eval_uniform, ← Probability.PMF.uniformOfFintype_map_equiv e,
      ← Probability.PMF.uniformOfFintype_prod]
    simp only [ProbComp.eval_bind, ih, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
      PMF.map_comp]
    congr 1
    funext b
    simp only [PMF.map, Function.comp_def]
    congr 1
    funext v
    simp [e, List.ofFn_succ]

/-! ### Bit strings -/

theorem foldl_ofBits (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b => 2 * acc + b.toNat) a = a * 2 ^ bs.length + ofBits bs := by
  induction bs generalizing a with
  | nil => simp [ofBits, Program.ofBitsBE]
  | cons b bs ih =>
    simp only [List.foldl_cons, ofBits, Program.ofBitsBE] at ih ⊢
    rw [ih, ih (2 * 0 + b.toNat), List.length_cons, pow_succ]
    ring

@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl

theorem ofBits_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) = b.toNat * 2 ^ bs.length + ofBits bs := by
  have := foldl_ofBits bs (2 * 0 + b.toNat)
  simp only [Nat.mul_zero, Nat.zero_add] at this
  simp only [ofBits, Program.ofBitsBE, List.foldl_cons, Nat.mul_zero, Nat.zero_add] at this ⊢
  exact this

theorem ofBits_lt (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [ofBits_cons, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    nlinarith

theorem bitsBE_succ (w x : ℕ) : IR.bitsBE (w + 1) x = x.testBit w :: IR.bitsBE w x := by
  simp [IR.bitsBE, List.range_succ]

@[simp] theorem length_bitsBE (w x : ℕ) : (IR.bitsBE w x).length = w := by
  simp [IR.bitsBE]

theorem ofBits_bitsBE (w x : ℕ) : ofBits (IR.bitsBE w x) = x % 2 ^ w := by
  induction w with
  | zero => simp [IR.bitsBE, Nat.mod_one]
  | succ w ih =>
    rw [bitsBE_succ, ofBits_cons, ih, length_bitsBE, Nat.mod_pow_succ, Nat.toNat_testBit]
    ring

theorem ofBits_bitsBE_of_lt {w x : ℕ} (h : x < 2 ^ w) : ofBits (IR.bitsBE w x) = x := by
  rw [ofBits_bitsBE, Nat.mod_eq_of_lt h]

theorem bitsBE_mod (w x : ℕ) : IR.bitsBE w (x % 2 ^ w) = IR.bitsBE w x := by
  unfold IR.bitsBE
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

theorem bitsBE_ofBits (bs : List Bool) : IR.bitsBE bs.length (ofBits bs) = bs := by
  induction bs with
  | nil => simp [IR.bitsBE]
  | cons b bs ih =>
    rw [List.length_cons, bitsBE_succ, ofBits_cons]
    have hlt := ofBits_lt bs
    congr 1
    · rw [Nat.mul_comm, Nat.testBit_mul_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      cases b <;> simp
    · rw [← bitsBE_mod]
      rw [show (b.toNat * 2 ^ bs.length + ofBits bs) % 2 ^ bs.length = ofBits bs by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]]
      exact ih

theorem bitsBE_injOn {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : IR.bitsBE w x = IR.bitsBE w y) : x = y := by
  rw [← ofBits_bitsBE_of_lt hx, ← ofBits_bitsBE_of_lt hy, h]

@[simp] theorem length_chunks (n w : ℕ) (bs : List Bool) : (chunks n w bs).length = n := by
  simp [chunks]

theorem chunk_lt (w : ℕ) (bs : List Bool) :
    ofBits ((bs.drop 0).take w ++ List.replicate (w - ((bs.drop 0).take w).length) false) <
      2 ^ w := by
  have h := ofBits_lt ((bs.drop 0).take w ++ List.replicate (w - ((bs.drop 0).take w).length) false)
  have hl : ((bs.drop 0).take w ++
      List.replicate (w - ((bs.drop 0).take w).length) false).length = w := by
    simp only [List.length_append, List.length_take, List.length_replicate]; omega
  rwa [hl] at h

theorem lt_of_mem_chunks {n w : ℕ} {bs : List Bool} {x : ℕ} (h : x ∈ chunks n w bs) :
    x < 2 ^ w := by
  simp only [chunks, List.mem_map, List.mem_range] at h
  obtain ⟨k, -, rfl⟩ := h
  have := chunk_lt w (bs.drop (k * w))
  simpa using this

@[simp] theorem all_chunks (n w : ℕ) (bs : List Bool) :
    (chunks n w bs).all (fun x => decide (x < 2 ^ w)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact fun _ h => lt_of_mem_chunks h

@[simp] theorem forall_lt_chunks (n w : ℕ) (bs : List Bool) :
    (∀ x ∈ chunks n w bs, x < 2 ^ w) = True :=
  eq_true fun _ h => lt_of_mem_chunks h

@[simp] theorem wordIn_single (n w : ℕ) (x : List Bool) :
    Program.wordIn [(n, w)] x = [chunks n w x] := rfl

theorem getElem_chunks {n w : ℕ} (bs : List Bool) {k : ℕ} (hk : k < (chunks n w bs).length) :
    (chunks n w bs)[k] = ofBits ((bs.drop (k * w)).take w ++
      List.replicate (w - ((bs.drop (k * w)).take w).length) false) := by
  simp [chunks]

theorem chunks_succ (n w : ℕ) (bs : List Bool) :
    chunks (n + 1) w bs = ofBits (bs.take w ++ List.replicate (w - (bs.take w).length) false) ::
      chunks n w (bs.drop w) := by
  simp only [chunks, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul,
    List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.succ_mul, Nat.add_comm, List.drop_drop]

/-- Bits cut into words and joined back. -/
theorem unchunk_chunks (n w : ℕ) (bs : List Bool) (h : bs.length = n * w) :
    unchunk w (chunks n w bs) = bs := by
  induction n generalizing bs with
  | zero => simp_all [chunks, unchunk]
  | succ n ih =>
    rw [chunks_succ]
    have ht : (bs.take w).length = w := by simp [Nat.succ_mul] at h; simp; omega
    simp only [unchunk, List.flatMap_cons] at ih ⊢
    have hb := bitsBE_ofBits (bs.take w)
    rw [ht] at hb
    rw [ht, Nat.sub_self, List.replicate_zero, List.append_nil, hb,
      ih _ (by simp [Nat.succ_mul] at h ⊢; omega), List.take_append_drop]

theorem drop_unchunk (w k : ℕ) (xs : List ℕ) :
    (unchunk w xs).drop (k * w) = unchunk w (xs.drop k) := by
  induction xs generalizing k with
  | nil => simp [unchunk]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [unchunk, List.flatMap_cons, List.drop_succ_cons] at ih ⊢
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (by simp), ih]

/-- Words joined into bits and cut back. -/
theorem chunks_unchunk (n w : ℕ) (xs : List ℕ) (hn : xs.length = n)
    (hx : ∀ x ∈ xs, x < 2 ^ w) : chunks n w (unchunk w xs) = xs := by
  apply List.ext_getElem (by simp [hn])
  intro k h1 h2
  rw [getElem_chunks, drop_unchunk, List.drop_eq_getElem_cons h2]
  simp only [unchunk, List.flatMap_cons]
  rw [List.take_left' (by simp)]
  simp only [length_bitsBE, Nat.sub_self, List.replicate_zero, List.append_nil]
  exact ofBits_bitsBE_of_lt (hx _ (List.getElem_mem h2))

@[simp] theorem length_unchunk (w : ℕ) (xs : List ℕ) : (unchunk w xs).length = xs.length * w := by
  induction xs with
  | nil => simp [unchunk]
  | cons x xs ih => simp only [unchunk, List.flatMap_cons, List.length_append, length_bitsBE,
      List.length_cons] at ih ⊢; rw [ih]; ring

/-! #### Elements of width one -/

@[simp] theorem natsToBits_bitsToNats (bs : List Bool) : natsToBits (bitsToNats bs) = bs := by
  simp [natsToBits, bitsToNats, Function.comp_def]

@[simp] theorem length_bitsToNats (bs : List Bool) : (bitsToNats bs).length = bs.length := by
  simp [bitsToNats]

@[simp] theorem length_natsToBits (xs : List ℕ) : (natsToBits xs).length = xs.length := by
  simp [natsToBits]

theorem lt_of_mem_bitsToNats {bs : List Bool} {x : ℕ} (h : x ∈ bitsToNats bs) : x < 2 := by
  simp only [bitsToNats, List.mem_map] at h
  obtain ⟨b, -, rfl⟩ := h
  cases b <;> simp

@[simp] theorem all_bitsToNats (bs : List Bool) :
    (bitsToNats bs).all (fun x => decide (x < 2 ^ 1)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, pow_one]
  exact fun _ h => lt_of_mem_bitsToNats h

/-- `l.all (· < c)` without a decidability instance, so that `simp` can rewrite `c`. -/
def allLt (l : List ℕ) (c : ℕ) : Bool := l.all fun x => Nat.blt x c

theorem all_decide_lt (l : List ℕ) (c : ℕ) : (l.all fun x => decide (x < c)) = allLt l c := by
  simp only [allLt]
  congr 1

theorem allLt_eq_true (l : List ℕ) (c : ℕ) : allLt l c = true ↔ ∀ x ∈ l, x < c := by
  simp [allLt]

@[simp] theorem allLt_chunks (n w : ℕ) (bs : List Bool) : allLt (chunks n w bs) (2 ^ w) = true :=
  (allLt_eq_true _ _).mpr (forall_lt_chunks n w bs ▸ trivial)

@[simp] theorem forall_lt_chunks_decide (n w : ℕ) (bs : List Bool) :
    (∀ x ∈ chunks n w bs, decide (x < 2 ^ w) = true) = True := by
  simp only [decide_eq_true_eq, forall_lt_chunks]

@[simp] theorem forall_lt_bitsToNats (bs : List Bool) :
    (∀ x ∈ bitsToNats bs, x < 2 ^ 1) = True :=
  eq_true fun _ h => by simpa using lt_of_mem_bitsToNats h

@[simp] theorem cbdValue_lt (w η : ℕ) (bs : List Bool) : cbdValue w η bs < 2 ^ w := by
  unfold cbdValue
  have h : (0 : ℤ) < 2 ^ w := by positivity
  have h1 := Int.emod_nonneg ((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) h.ne'
  have h2 := Int.emod_lt_of_pos ((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) h
  have h3 := Int.toNat_of_nonneg h1
  zify
  rw [h3]
  exact_mod_cast h2

@[simp] theorem mod_two_pow_lt (x w : ℕ) : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)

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

@[simp] theorem toNat_lt_two_pow_one (b : Bool) : b.toNat < 2 ^ 1 := by cases b <;> simp

theorem bitsToNats_natsToBits {xs : List ℕ} (h : ∀ x ∈ xs, x < 2) :
    bitsToNats (natsToBits xs) = xs := by
  simp only [bitsToNats, natsToBits, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  apply List.map_congr_left
  intro x hx
  have := h x hx
  interval_cases x <;> rfl

theorem bitsBE_one_of_lt {x : ℕ} (h : x < 2) : IR.bitsBE 1 x = [x != 0] := by
  interval_cases x <;> rfl

theorem unchunk_one {xs : List ℕ} (h : ∀ x ∈ xs, x < 2) : unchunk 1 xs = natsToBits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [unchunk, natsToBits, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [bitsBE_one_of_lt (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem unchunk_one_bitsToNats (bs : List Bool) : unchunk 1 (bitsToNats bs) = bs := by
  rw [unchunk_one (fun _ h => lt_of_mem_bitsToNats h), natsToBits_bitsToNats]

theorem chunks_one (bs : List Bool) : chunks bs.length 1 bs = bitsToNats bs := by
  have h := chunks_unchunk bs.length 1 (bitsToNats bs) (by simp)
    (fun _ h => by simpa using lt_of_mem_bitsToNats h)
  rwa [unchunk_one_bitsToNats] at h

/-! #### Fitting -/

@[simp] theorem length_fit (n : ℕ) (xs : List ℕ) : (fit n xs).length = n := by
  simp [fit]

theorem fit_of_length {n : ℕ} {xs : List ℕ} (h : xs.length = n) : fit n xs = xs := by
  simp [fit, ← h]

theorem all_fit {n b : ℕ} {xs : List ℕ} (hb : 0 < b) (h : ∀ x ∈ xs, x < b) :
    ∀ x ∈ fit n xs, x < b := by
  intro x hx
  simp only [fit] at hx
  rcases List.mem_append.mp (List.mem_of_mem_take hx) with h' | h'
  · exact h x h'
  · rw [List.eq_of_mem_replicate h']; exact hb

@[simp] theorem forall_lt_fit_bitsToNats (n : ℕ) (bs : List Bool) :
    (∀ x ∈ fit n (bitsToNats bs), x < 2 ^ 1) = True :=
  eq_true (all_fit (by norm_num) fun _ h => by simpa using lt_of_mem_bitsToNats h)

/-! #### Framing -/

theorem frameBits_eq_frame (bs : List Bool) : frameBits bs = Turing.MultiTapeTM.frame bs := rfl

theorem encodeTuple_cons (w : List Bool) (ws : List (List Bool)) :
    encodeTuple (w :: ws) = frameBits w ++ encodeTuple ws := rfl

@[simp] theorem encodeTuple_nil : encodeTuple [] = [] := rfl

@[simp] theorem length_frameBits (bs : List Bool) : (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [frameBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem frameBits_getElem_odd (bs : List Bool) (i : ℕ) (h : i < bs.length) :
    (frameBits bs)[2 * i + 1]'(by simp; omega) = bs[i] := by
  induction bs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have := ih i (by simpa using h)
      simp only [frameBits, List.flatMap_cons, List.cons_append, List.nil_append] at this ⊢
      simp only [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, List.getElem_cons_succ]
      simpa using this

/-! ### Arrays -/

theorem zipIdx_foldl_set (xs l : List ℕ) (i k : ℕ) (h : i + k + xs.length ≤ l.length) :
    (xs.zipIdx k).foldl (fun a (p : ℕ × ℕ) => a.set! (i + p.2) p.1) l.toArray =
      (l.take (i + k) ++ xs ++ l.drop (i + k + xs.length)).toArray := by
  induction xs generalizing k l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [show (l.toArray.set! (i + k) x) = (l.set (i + k) x).toArray by
      simp only [Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray]]
    simp only [List.length_cons] at h
    rw [ih (k := k + 1) (l := l.set (i + k) x) (by simp; omega)]
    congr 1
    have hlt : i + k < l.length := by omega
    rw [show i + (k + 1) = i + k + 1 by omega, List.take_succ_eq_append_getElem (by simpa),
      List.getElem_set_self, List.take_set_of_le (by omega),
      List.drop_set_of_lt (by omega)]
    simp only [List.length_cons, List.append_assoc, List.singleton_append]
    congr 3
    omega

/-- The array written by `writeRef`. -/
theorem write_array (xs : List ℕ) (a : Array ℕ) (i : ℕ) (h : i + xs.length ≤ a.size) :
    xs.zipIdx.foldl (fun a (x, k) => a.set! (i + k) x) a =
      (a.toList.take i ++ xs ++ a.toList.drop (i + xs.length)).toArray := by
  have := zipIdx_foldl_set xs a.toList i 0 (by simpa using h)
  simpa using this

theorem write_array_zero (xs : List ℕ) (a : Array ℕ) (h : xs.length ≤ a.size) :
    xs.zipIdx.foldl (fun a p => a.set! p.2 p.1) a =
      (xs ++ a.toList.drop xs.length).toArray := by
  have := zipIdx_foldl_set xs a.toList 0 0 (by simpa using h)
  simpa using this

theorem write_array' (xs : List ℕ) (a : Array ℕ) (i : ℕ) (h : i + xs.length ≤ a.size) :
    xs.zipIdx.foldl (fun a p => a.set! (i + p.2) p.1) a =
      (a.toList.take i ++ xs ++ a.toList.drop (i + xs.length)).toArray := by
  have := zipIdx_foldl_set xs a.toList i 0 (by simpa using h)
  simpa using this

/-- The decimal numeral of `n` reads back as `n`. -/
theorem toNat?_toString (n : ℕ) : (toString n).toNat? = some n := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hu : ∀ c ∈ (toString n).toList, c ≠ '_' := by
    intro c hc h; have := hd c hc; subst h; simp at this
  have hne : (toString n).toList ≠ [] := by
    rw [show toString n = n.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  have hnat : (toString n).isNat = true := by
    rw [String.isNat_iff]
    refine ⟨fun h => hne (by rw [h]; rfl), fun c hc => Or.inl (hd c hc), fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · exact hu '_' (h.subset (by simp)) rfl
    · exact hu '_' (List.mem_of_head? h) rfl
    · exact hu '_' (List.mem_of_getLast? h) rfl
  rw [String.toNat?_eq_some_ofDigitChars hnat, List.filter_eq_self.2]
  · rw [show toString n = n.repr from rfl, Nat.toList_repr, Nat.ofDigitChars_ten_toDigits]
  · intro c hc; simpa using hu c hc

@[simp] theorem toNat?_zero : "0".toNat? = some 0 := toNat?_toString 0

/-- The elements read by `readRef`. -/
theorem read_array (a : Array ℕ) (i c : ℕ) (h : i + c ≤ a.size) :
    (List.range c).map (fun k => a[i + k]!) = (a.toList.drop i).take c := by
  obtain ⟨l⟩ := a
  simp only [List.size_toArray] at h
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem!_toArray,
      List.getElem_take, List.getElem_drop]
    rw [getElem!_pos l (i + j) (by omega)]

theorem read_array_zero (a : Array ℕ) (c : ℕ) (h : c ≤ a.size) :
    (List.range c).map (fun k => a[k]!) = a.toList.take c := by
  have := read_array a 0 c (by simpa using h)
  simpa using this

end SigabaNeo.Examples.Regev
