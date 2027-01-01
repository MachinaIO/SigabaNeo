import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tiles
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Trials

/-!
# The public row and secret in the NAND key generator

The transformed left block and the primary secret are bound once.
Their slots feed all dot products for the right block. The return value
keeps both public blocks in device order and the secret in digit-major
order, followed by an abort bit. A failed call returns no key material.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.RingMatrix (reduce)

open Cslib PtxSym Transform SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Fixed.Unsigned (Word U64 Context Flag)
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile
open Profile

variable {C : Context} {w : ℕ} {r : C.Input}

def leftBlock (v : KeyInput C w) : Tiles C 136 :=
  bundle (.refl _) fun i ↦ transform mainTable fun j ↦ (leftTrial v (i,j)).data

def secretBlock (v : KeyInput C w) : Tiles C (w*136) :=
  bundle (finProdFinEquiv (m := w) (n := 136)) fun i ↦ transform mainTable fun j ↦
    Rns.subMod 2013265921 (secretTrial v (i.1,i.2,j)).data (.lit 2)

def rightBlock (b w : ℕ) (a : Tiles C 136) (t : Tiles C (w*136)) : Tiles C w :=
  bundle (.refl _) fun j ↦ collect32 (fun s ↦
    let terms := dot 2013265921 136
      (fun i ↦ readDword (select (.refl _) a i) s)
      (fun i ↦ readDword (select finProdFinEquiv t (j,i)) s)
    Rns.subMod 2013265921 (.lit (UInt64.ofNat ((b : ZMod 2013265921)^j.val).val)) terms) 1024

def keyLimb (p : ℕ) (t : Secret w) (i : Fin w × Fin 136) := reduce 1024 p (t i.1 i.2)

def secretBits (t : Secret w) := tiles mainTable finProdFinEquiv (keyLimb 2013265921 t)

def publicBits (a : Public w) :=
  tiles mainTable (.refl (Fin w)) (a ∘ Sum.inr) ++ tiles mainTable (.refl (Fin 136)) (a ∘ Sum.inl)

theorem leftBlock_eq {v : KeyInput C w} {x : LeftIndex → Option (Fin 2013265921)}
    (h : ∀ i, (leftTrial v i).eval r = Rns.trialResult (x i)) (hx : ∀ i, (x i).isSome) :
    (leftBlock v).bits r =
      tiles mainTable (.refl _) (leftEquiv 1024 136 2013265921 fun i ↦ (x i).get (hx i)) := by
  apply bundle_eq
  intro i
  apply transform_eq
  intro j
  exact trial_value (h (i,j)) (hx (i,j))

theorem secretBlock_eq {v : KeyInput C w} {x : SecretIndex w → Option (Fin 5)}
    (h : ∀ i, (secretTrial v i).eval r = Rns.trialResult (x i)) (hx : ∀ i, (x i).isSome) :
    (secretBlock v).bits r = secretBits (SigabaNeo.Lattices.Trapdoor.MP12.decode 2
      (codeEquiv 1024 136 w 5 fun i ↦ (x i).get (hx i))) := by
  apply bundle_eq
  intro i
  apply transform_eq
  intro j
  let z := (x (i.1,i.2,j)).get (hx _)
  change Holds r _ (short 2 z : ZMod 2013265921)
  rw [short, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  refine minus mainTable ?_ ?_
  · rw [Holds, ZMod.val_natCast_of_lt (by have := z.isLt; omega)]
    exact trial_value (h _) (hx _)
  · rw [Holds, Word.value_lit, ZMod.val_natCast_of_lt (by decide)]
    rfl

theorem rightBlock_eq (b : ℕ) {a : Tiles C 136} {t : Tiles C (w*136)}
    {l : Left 1024 136 2013265921} {s : Secret w}
    (ha : a.bits r = tiles mainTable (.refl _) l)
    (ht : t.bits r = secretBits s) :
    (rightBlock b w a t).bits r =
      tiles mainTable (.refl (Fin w))
        (publicRow l (rowGadget 1024 2013265921 b) (residues 2013265921 s) ∘ Sum.inr) := by
  apply bundle_eq
  intro j
  apply store
  intro k hk
  let u : Fin 1024 := ⟨k,hk⟩
  have he : Fin.ofNat 1024 k = u := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hk
  simp only [Function.comp_apply, publicRow, Sum.elim_inr, rowGadget, nsmul_eq_mul,
    mul_one, he, mainTable.transform_at, map_sub, map_natCast, map_pow, map_sum, map_mul,
    Nat.cast_pow]
  exact minus mainTable (constant r _) (dot_eq mainTable
    (fun i ↦ read_at mainTable _ ha i u) (fun i ↦ read_at mainTable _ ht (j,i) u))

/-- High bit set on failure, otherwise the concatenation of the two
primary arrays. Secret-derived caches never enter a public result. -/
abbrev keyWidth (w : ℕ) : SigabaNeo.Fixed.Width :=
  ⟨1 + ((32*1024)*(w*136) + ((32*1024)*w + (32*1024)*136)), by omega⟩

def keyBits : Option (Public w × Secret w) → BitVec (keyWidth w).n
  | none => BitVec.ofBool true ++ (0 : BitVec ((32*1024)*(w*136) + ((32*1024)*w + (32*1024)*136)))
  | some (a,t) => BitVec.ofBool false ++ (secretBits t ++ publicBits a)

def successful (b w : ℕ) (a : Tiles C 136) (t : Tiles C (w*136)) : Word C (keyWidth w).n :=
  a.share t fun l s ↦ (Word.constant 1 0).cat (s.cat ((rightBlock b w l s).cat l))

theorem successful_eq (b : ℕ) {a : Tiles C 136} {t : Tiles C (w*136)}
    {l : Left 1024 136 2013265921} {s : Secret w}
    (ha : a.bits r = tiles mainTable (.refl _) l)
    (ht : t.bits r = secretBits s) :
    (successful b w a t).bits r = keyBits (some
      (publicRow l (rowGadget 1024 2013265921 b) (residues 2013265921 s),s)) := by
  unfold successful
  apply Word.share_eq
  intro D x a' t' ha' ht'
  rw [Word.bits_cat, Word.bits_constant, Word.bits_cat, ht', ht, Word.bits_cat,
    rightBlock_eq b (ha'.trans ha) (ht'.trans ht), ha', ha]
  rfl

def keyNet (b w : ℕ) (v : KeyInput C w) : Word C (keyWidth w).n :=
  let ok := (complete finProdFinEquiv (leftTrial v)).and
    (complete (secretIndex w) (secretTrial v))
  Word.choose ok (successful b w (leftBlock v) (secretBlock v))
    ((Word.constant 1 1).cat (Word.constant _ 0))

theorem keyNet_eq (b : ℕ) (hw : w ≤ 60) (v : KeyInput C w) (r : C.Input) :
    (keyNet b w v).bits r = keyBits (Layout.trapGen b w (Hardware.tapeBytes (v.bits r).toFin)) := by
  let u := rawKey w (Hardware.tapeBytes (v.bits r).toFin)
  let l := fun i ↦ Algo.Rejection.first (2^64) 2013265921 5 (u.1 i)
  let s := fun i ↦ Algo.Rejection.first (2^64) 5 3 (u.2 i)
  have ha : ∀ i, (leftTrial v i).eval r = Rns.trialResult (l i) := leftTrial_eq v r
  have ht : ∀ i, (secretTrial v i).eval r = Rns.trialResult (s i) := secretTrial_eq v r
  rw [Layout.trapGen_eq _ hw, Function.comp_apply, Function.comp_apply]
  change _ = keyBits (keyGen b u)
  simp only [keyNet, Word.bits_choose, Flag.test_and, Bool.and_eq_true,
    complete_eq finProdFinEquiv ha, complete_eq (secretIndex w) ht]
  change _ = keyBits (do
    let a ← (collect l).map (leftEquiv 1024 136 2013265921)
    let x ← (collect s).map (codeEquiv 1024 136 w 5)
    pure (trapGen 2 (rowGadget 1024 2013265921 b) a x))
  by_cases hl : ∀ i, (l i).isSome
  · by_cases hs : ∀ i, (s i).isSome
    · rw [ite_eq_left ⟨hl,hs⟩, collect, collect, dite_eq_left hl, dite_eq_left hs]
      exact successful_eq b (leftBlock_eq ha hl) (secretBlock_eq ht hs)
    · rw [ite_eq_right (by exact fun h ↦ hs h.2), collect, collect, dite_eq_left hl,
        dite_eq_right hs, Word.bits_cat, Word.bits_constant, Word.bits_constant]
      rfl
  · rw [ite_eq_right (by exact fun h ↦ hl h.1), collect, dite_eq_right hl, Word.bits_cat,
      Word.bits_constant, Word.bits_constant]
    rfl

private abbrev publicWidth (w : ℕ) := (32*1024)*w + (32*1024)*136
private abbrev payloadWidth (w : ℕ) := (32*1024)*(w*136) + publicWidth w

noncomputable def readPublic (v : BitVec (publicWidth w)) : Public w :=
  Sum.elim (unpack mainTable (.refl _) (v.extractLsb' 0 ((32*1024)*136)))
    (unpack mainTable (.refl _) (v.extractLsb' ((32*1024)*136) ((32*1024)*w)))

noncomputable def readSecret (v : TileBits (w*136)) : Secret w :=
  let t := unpack mainTable finProdFinEquiv v
  fun j i ↦ .ofCoeffs fun k ↦ Recovery.centered ((t (j,i)).coeffs k).val

noncomputable def readKeyBits (v : BitVec (keyWidth w).n) : Option (Public w × Secret w) :=
  if v.extractLsb' (payloadWidth w) 1 = BitVec.ofBool true then none
  else
    let bits := v.extractLsb' 0 (payloadWidth w)
    some (readPublic (bits.extractLsb' 0 (publicWidth w)),
      readSecret (bits.extractLsb' (publicWidth w) ((32*1024)*(w*136))))

theorem read_public (a : Public w) : readPublic (publicBits a) = a := by
  rw [readPublic, publicBits, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
    unpack_tiles, unpack_tiles]
  funext i
  cases i <;> rfl

theorem read_secret {s : Secret w} (h : ∀ j i k, |(s j i).coeffs k| ≤ (2 : ℤ)) :
    readSecret (secretBits s) = s := by
  rw [readSecret, secretBits, unpack_tiles]
  funext j i
  ext k
  change Recovery.centered (↑((s j i).coeffs k) : ZMod 2013265921).val = _
  have he := Recovery.centered_eq ((h j i k).trans (by decide))
  unfold Recovery.q at he
  rwa [← ZMod.val_intCast, Int.toNat_natCast] at he

theorem read_key {b : ℕ} (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    (v : ByteArray) :
    readKeyBits (keyBits (Layout.trapGen b w v)) = Layout.trapGen b w v := by
  cases e : Layout.trapGen b w v with
  | none =>
    rw [readKeyBits, keyBits, BitVec.extractLsb'_append_eq_left, ite_eq_left rfl]
  | some p =>
    obtain ⟨a,t⟩ := p
    rw [readKeyBits, keyBits, BitVec.extractLsb'_append_eq_left, ite_eq_right (by decide),
      BitVec.extractLsb'_append_eq_right]
    dsimp only
    rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left, read_public,
      read_secret (Layout.trapGen_correct hb hc hw e).2]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability Hardware Gates
open SigabaNeo.Fixed (Env Subcircuit)
open SigabaNeo.Lattices.Trapdoor.MP12 SigabaNeo.Lattices.GPU.Trapdoor.Profile

variable {w b : ℕ}

def trapdoorSample (b w : ℕ) : Subcircuit [] [.uint (keyWidth w)] :=
  SigabaNeo.Lattices.GPU.draw ⟨"TrapdoorSample", by decide⟩
    (c := 8*Layout.keyWords w) (by unfold Layout.keyWords; omega) (keyWidth w) (keyNet b w)

def keyOutput (b w : ℕ) (v : ByteArray) : Env [.uint (keyWidth w)] :=
  .cons ⟨keyBits (Layout.trapGen b w v)⟩ .nil

noncomputable def readKeyOutput (x : Env [.uint (keyWidth w)]) : Option (Public w × Secret w) :=
  readKeyBits (x.get .here).data

private theorem read_one (z : BitVec (keyWidth w).n) :
    readKeyOutput (w := w) (.cons ⟨z⟩ .nil) = readKeyBits z := rfl

theorem keyOutput_read (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (v : ByteArray) :
    readKeyOutput (keyOutput b w v) = Layout.trapGen b w v := by
  rw [keyOutput, read_one, read_key hb hc hw]

/-- The circuit uses exactly the byte tape of the key generation model. -/
theorem trapdoorSample_correct (b : ℕ) (hw : w ≤ 60) :
    Agreement (trapdoorSample b w) (8*Layout.keyWords w) (fun _ ↦ keyOutput b w) := by
  unfold trapdoorSample
  apply draw_agreement
  intro C v r
  rw [keyOutput, keyNet_eq _ hw]

theorem trapdoorSample_distribution (b : ℕ) (hw : w ≤ 60) (x : Env []) :
    (uniformCoinBytes (8*Layout.keyWords w)).map (keyOutput b w) =
      (trapdoorSample b w).circuit.law x :=
  (trapdoorSample_correct b hw).distribution x

/-- Every key returned by the NAND circuit decodes exactly, with no
assumption that any of the 64-bit trials succeeded. -/
theorem trapdoorSample_read (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    (x : Env []) (r : BitVec (trapdoorSample b w).circuit.coins) :
    readKeyOutput ((trapdoorSample b w).circuit.run x r) =
      Layout.trapGen b w (tapeBytes (r.cast (trapdoorSample_correct b hw).coins).toFin) := by
  rw [← (trapdoorSample_correct b hw).refines x r, keyOutput_read hb hc hw]

private theorem mapped_law {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β}
    {g : β → γ} {a : α → γ} (hq : p.map f = q) (ha : ∀ r, g (f r) = a r) :
    q.map g = p.map a :=
  (congrArg (fun z : PMF β ↦ z.map g) hq.symm).trans
    ((PMF.map_comp ..).trans (congrArg (fun z : α → γ ↦ p.map z) (funext ha)))

set_option synthInstance.maxSize 2048 in
theorem trapdoorSample_law (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (x : Env []) :
    ((trapdoorSample b w).circuit.law x).map (readKeyOutput (w := w)) =
      (PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (keyGen b) :=
  (mapped_law (g := readKeyOutput (w := w)) (a := Layout.trapGen b w)
    (trapdoorSample_distribution b hw x) (keyOutput_read hb hc hw)).trans (Layout.key_law b hw)

end SigabaNeo.Lattices.GPU.Trapdoor
