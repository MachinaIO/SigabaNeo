import PE.ExpLUT.Practical.ExtensionLaw
import PE.ExpLUT.Practical.FiniteCore

/-! Fixed-address extension sampling and joint distribution with anchor randomness. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open Cslib Cslib.Probability
open BlockSampler (gather)
open scoped ENNReal
open SigabaNeo.Encode SigabaNeo.Tape.Reject
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2400000

section

def word (w : List Bool) : Word :=
  ⟨ofMSB w % unit, Nat.mod_lt _ (by decide)⟩

def words (w : List Bool) : Triple :=
  (word (w.take 64), word ((w.drop 64).take 64), word ((w.drop 64).drop 64))

def one (p : Profile) (w : BitString 192) := attempt p (words (List.ofFn w))

variable {α : Type}

def first : (r : ℕ) → (Fin r → Option α) → Option α
  | 0, _ => none
  | r+1, f => match f 0 with
    | some x => some x
    | none => first r (fun j => f j.succ)

def layer {b : ℕ} (read : BitString b → Option α) (r : ℕ)
    (x : BitString (r*b)) : Option α :=
  first r fun i => read (BitString.block x i)

/-- Each candidate gets exactly 128 reserved triples, even if the first
one was accepted outside the inclusive cutoff. -/
def width : ℕ := 128*192

def readCandidate (p : Profile) (encode : ℤ → α) (x : BitString width) :=
  applyCut p encode (layer (one p) 128 x)

def readSlot (p : Profile) (encode : ℤ → α) (r : ℕ) :=
  layer (readCandidate p encode) r

/-- MSB-first decoding, retry on rejection and per-slot independent candidates. -/
def BlockLaw : Prop :=
  ((PMF.uniformOfFintype (BitString 192)).map (words ∘ List.ofFn) =
    PMF.uniformOfFintype Triple) ∧
  (∀ (α : Type) (b : ℕ) (read : BitString b → Option α) (r : ℕ),
    (PMF.uniformOfFintype (BitString (r*b))).map (layer read r) =
      retry ((PMF.uniformOfFintype (BitString b)).map read) r) ∧
  (∀ (α : Type) (p : Profile) (encode : ℤ → α) (r : ℕ),
    (PMF.uniformOfFintype (BitString (r*width))).map (readSlot p encode r) =
      retry (candidate p encode 128) r)

private theorem read_bits (v : Fin (2^64)) : word ((msbEnc 64).enc v) = v := by
  apply Fin.ext
  change ofMSB ((msbEnc 64).enc v) % unit = v.val
  rw [ofMSB_msbEnc]
  exact Nat.mod_eq_of_lt v.isLt

theorem words_enc (t : CDT.Block.Coins 64) : words (FiniteSampler.triple.enc t) = t := by
  let e := msbEnc 64
  let d := e.prod e
  change (word (((e.prod d).enc t).take 64),
    word ((((e.prod d).enc t).drop 64).take 64),
    word ((((e.prod d).enc t).drop 64).drop 64)) = t
  rw [e.prod_take d t, e.prod_drop d t, e.prod_take e t.2, e.prod_drop e t.2]
  exact Prod.ext (read_bits t.1) (Prod.ext (read_bits t.2.1) (read_bits t.2.2))

private theorem three :
    (PMF.uniformOfFintype (BitString 192)).map (words ∘ List.ofFn) =
      PMF.uniformOfFintype Triple := by
  let e : FixedEnc Triple (64+(64+64)) := FiniteSampler.triple
  have he : words ∘ e.enc = id := funext words_enc
  have hc : Fintype.card Triple = 2^(64+(64+64)) := by
    simp only [Triple, Word, Fintype.card_prod, Fintype.card_fin]
    rw [pow_add, pow_add]
    rfl
  change (PMF.uniformOfFintype (BitString (64+(64+64)))).map (words ∘ List.ofFn) = _
  rw [← PMF.map_comp]
  change (BitString.uniformList (64+(64+64))).map words = _
  rw [← uniform_map_enc e hc, PMF.map_comp, he, PMF.map_id]

private theorem choose {α β : Type} [Fintype β] [Nonempty β] (read : β → Option α)
    (r : ℕ) :
    (PMF.uniformOfFintype (Fin r → β)).map (fun f => first r (fun i => read (f i))) =
      retry ((PMF.uniformOfFintype β).map read) r := by
  induction r with
  | zero =>
    change (PMF.uniformOfFintype _).map (fun _ => none) = PMF.pure none
    exact PMF.map_const _ _
  | succ r ih =>
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (r+1) => β)),
      PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind, retry, PMF.bind_map]
    apply congrArg (PMF.bind (PMF.uniformOfFintype β))
    funext x
    simp only [PMF.map_comp, Function.comp_def, Fin.consEquiv, Equiv.coe_fn_mk,
      first, Fin.cons_zero, Fin.cons_succ]
    cases read x with
    | none => exact ih
    | some a => exact PMF.map_const _ _

private theorem repeated (α : Type) (b : ℕ) (read : BitString b → Option α) (r : ℕ) :
    (PMF.uniformOfFintype (BitString (r*b))).map (layer read r) =
      retry ((PMF.uniformOfFintype (BitString b)).map read) r := by
  let e : BitString (r*b) ≃ (Fin r → BitString b) := BitString.blocksEquiv
  change (PMF.uniformOfFintype _).map ((fun f : Fin r → BitString b =>
    first r fun i => read (f i)) ∘ e) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  exact choose read r

theorem block_law : BlockLaw := by
  refine ⟨three, repeated, ?_⟩
  intro α p encode r
  rw [readSlot, repeated]
  have h : (PMF.uniformOfFintype (BitString 192)).map (one p) = trial p := by
    change (PMF.uniformOfFintype _).map (attempt p ∘ (words ∘ List.ofFn)) = _
    rw [← PMF.map_comp, three]
    rfl
  have ha : (PMF.uniformOfFintype (BitString width)).map (readCandidate p encode) =
      candidate p encode 128 := by
    change (PMF.uniformOfFintype (BitString (128*192))).map
      (applyCut p encode ∘ layer (one p) 128) = _
    rw [← PMF.map_comp, repeated, h]
    rfl
  rw [ha]

end

section

/-- n extension coefficients, g anchor bits, and r extra candidate intervals.
The original extension prefix and the original anchor bits stay in place. -/
def tapeBits (n g r : ℕ) := (r+1)*(n*width) + g

def offset (n g i c : ℕ) := c*(n*width) + i*width + (if c = 0 then 0 else g)

abbrev Region (n g r : ℕ) := (Fin n × Fin ((r+1)*width)) ⊕ Fin g

def address (n g r : ℕ) : Region n g r → ℕ
  | .inl (i,x) =>
    let z : Fin (r+1) × Fin width := finProdFinEquiv.symm x
    offset n g i.val z.1.val + z.2.val
  | .inr j => n*width + j.val

def slice (w : List Bool) (start len : ℕ) : BitString len :=
  fun j => w.getD (start+j.val) false

variable {α : Type}

def indexed (p : Profile) (encode : ℤ → α) (n g r : ℕ) (w : List Bool) :
    Option (Fin n → α) × List Bool :=
  (gather fun i : Fin n => first (r+1) fun j =>
    readCandidate p encode (slice w (offset n g i.val j.val) width),
   List.ofFn (slice w (n*width) g))

/-- The reserved anchor load is independent of the entire extension,
including the event that even one signed coefficient failed. -/
noncomputable def separate [Fintype α] (p : Profile) (encode : ℤ → α) (n g r : ℕ) :=
  (extension p encode n (r+1)).bind fun v => (BitString.uniformList g).map (v, ·)

def calSlots := (774716 - 256 * 295) * 32768
def calGap := 256 * (2 * 295 + 30) * 32768 * width

/-- The tape preserves the original anchor bits and separates the additional candidates. -/
def IndexedLaw : Prop :=
  (∀ n g r, Function.Injective (address n g r) ∧
    (∀ j, (∃ i, address n g r i = j) ↔ j < tapeBits n g r)) ∧
  (∀ (α : Type) [Fintype α] (p : Profile) (encode : ℤ → α) (n g r : ℕ),
    (BitString.uniformList (tapeBits n g r)).map (indexed p encode n g r) =
      separate p encode n g r) ∧
  (tapeBits calSlots calGap 0 = 10795081531392 * 64 ∧
    tapeBits calSlots calGap 4 = 45986768486400 * 64 ∧
    ∀ c : ℕ, offset calSlots calGap 0 (c+1) =
      (10795081531392 + c * 8797921738752) * 64)

private theorem flat {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val * n + j.val := by
  change j.val + n * i.val = _
  ac_rfl

private def index {n g r : ℕ} (x : Region n g r) : Fin (tapeBits n g r) :=
  ⟨address n g r x, by
    have h : n*width ≤ (r+1)*(n*width) := by rw [Nat.succ_mul]; omega
    unfold tapeBits
    cases x with
    | inr j => simp only [address]; omega
    | inl y =>
      obtain ⟨i,x⟩ := y
      obtain ⟨⟨c,b⟩,rfl⟩ := finProdFinEquiv.surjective x
      simp only [address, Equiv.symm_apply_apply, offset]
      have ht := (finProdFinEquiv (c,finProdFinEquiv (i,b))).isLt
      simp only [flat] at ht
      split <;> omega⟩

private theorem before {n r : ℕ} (i : Fin n) (c : Fin (r+1)) (b : Fin width) :
    (finProdFinEquiv (c,finProdFinEquiv (i,b))).val < n*width ↔ c.val = 0 := by
  rw [flat]
  constructor
  · intro h
    by_contra hc
    have hl : n*width ≤ c.val*(n*width) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (n*width)
        (show 1 ≤ c.val by omega)
    omega
  · intro hc
    rw [hc, zero_mul, zero_add]
    exact (finProdFinEquiv (i,b)).isLt

private theorem address_injective (n g r : ℕ) : Function.Injective (address n g r) := by
  rintro (⟨i,x⟩|a) (⟨j,y⟩|b) h
  · obtain ⟨⟨c,u⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨d,v⟩,rfl⟩ := finProdFinEquiv.surjective y
    have h1 := before i c u
    have h2 := before j d v
    simp only [flat] at h1 h2
    simp only [address, Equiv.symm_apply_apply, offset] at h
    have he : finProdFinEquiv (c,finProdFinEquiv (i,u)) =
        finProdFinEquiv (d,finProdFinEquiv (j,v)) := by
      apply Fin.ext
      simp only [flat]
      split_ifs at h <;> omega
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    rfl
  · obtain ⟨⟨c,u⟩,rfl⟩ := finProdFinEquiv.surjective x
    have h1 := before i c u
    simp only [flat] at h1
    simp only [address, Equiv.symm_apply_apply, offset] at h
    split_ifs at h <;> omega
  · obtain ⟨⟨d,v⟩,rfl⟩ := finProdFinEquiv.surjective y
    have h2 := before j d v
    simp only [flat] at h2
    simp only [address, Equiv.symm_apply_apply, offset] at h
    split_ifs at h <;> omega
  · simp only [address] at h
    exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

private noncomputable def positions (n g r : ℕ) : Region n g r ≃ Fin (tapeBits n g r) :=
  Equiv.ofBijective index (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => address_injective _ _ _ (congrArg Fin.val h), ?_⟩
    rw [Fintype.card_fin]
    simp only [Region, tapeBits, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring)

private noncomputable def grouping (n g r : ℕ) :
    BitString (tapeBits n g r) ≃ (Fin n → BitString ((r+1)*width)) × BitString g :=
  (Equiv.arrowCongr (positions n g r).symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))

variable {α : Type} (p : Profile) (encode : ℤ → α) (n g r : ℕ)

private def join (x : Fin n → BitString ((r+1)*width)) :=
  gather fun i => readSlot p encode (r+1) (x i)

private theorem pointwise : indexed p encode n g r =
    (fun t => (join p encode n r t.1, List.ofFn t.2)) ∘
      grouping n g r ∘ BitString.ofList (tapeBits n g r) := by
  funext w
  apply Prod.ext
  · apply congrArg gather
    funext i
    unfold readSlot layer
    apply congrArg (first (r+1))
    funext c
    apply congrArg (readCandidate p encode)
    funext j
    change w.getD (offset n g i.val c.val + j.val) false =
      w.getD (address n g r (.inl (i,finProdFinEquiv (c,j)))) false
    rw [address, Equiv.symm_apply_apply]
  · rfl

private theorem row [Fintype α] (hb : BlockLaw) :
    (PMF.uniformOfFintype (Fin n → BitString ((r+1)*width))).map (join p encode n r) =
      extension p encode n (r+1) := by
  unfold extension batch BlockSampler.independent
  rw [← hb.2.2 α p encode (r+1)]
  rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
  rfl

private theorem joint [Fintype α] (hb : BlockLaw) :
    (BitString.uniformList (tapeBits n g r)).map (indexed p encode n g r) =
      separate p encode n g r := by
  rw [pointwise, ← PMF.map_comp, ← PMF.map_comp, BitString.uniformList_ofList,
    PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod, PMF.map_bind,
    separate, ← row p encode n r hb, PMF.bind_map]
  simp only [BitString.uniformList, PMF.map_comp, Function.comp_def]

theorem indexed_law : IndexedLaw := by
  have hb := block_law
  refine ⟨?_, fun _ _ p encode n g r => joint p encode n g r hb, by decide, by decide, ?_⟩
  · intro n g r
    refine ⟨address_injective _ _ _, fun j => ⟨?_, ?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (index i).isLt
    · intro hj
      obtain ⟨i,hi⟩ := (positions n g r).surjective ⟨j,hj⟩
      exact ⟨i,congrArg Fin.val hi⟩
  · intro c
    simp only [offset, Nat.succ_ne_zero, ↓reduceIte, calSlots, calGap, width]
    ring

end

section

variable {α β : Type}

def readKey (p : Profile) (encode : ℤ → α) (n g r : ℕ)
    (post : (Fin n → α) → List Bool → Option β) (w : List Bool) : Option β :=
  let (v,a) := indexed p encode n g r w
  v.bind (post · a)

def stage (p : Profile) (encode : ℤ → α) (n g r : ℕ)
    (post : (Fin n → α) → List Bool → Option β) : PMF (Option β) :=
  (BitString.uniformList (tapeBits n g r)).map (readKey p encode n g r post)

/-- Retried KeyGen has a common success multiplier even for adaptive anchor sampling. -/
def StageLaw : Prop :=
  ∀ (α β : Type) [Fintype α] (encode : ℤ → α) (n g : ℕ)
    (post : (Fin n → α) → List Bool → Option β) (p : Profile),
    p = short ∨ p = long →
    (∀ r y, stage p encode n g r post (some y) =
      scale (candidate p encode 128) (r+1) ^ n *
        stage p encode n g 0 post (some y)) ∧
    (∀ r, risk p n (r+1) ≤ (stage p encode n g r post none).toReal) ∧
    (p = long → n = calSlots → 1/2 < (stage p encode n g 0 post none).toReal) ∧
    (∀ δ : ℝ≥0∞, n ≤ 22911254528 →
      (∀ v, extension p encode n 5 (some v) ≠ 0 →
        ((BitString.uniformList g).map (post v)) none ≤ δ) →
      stage p encode n g 4 post none ≤ ENNReal.ofReal (1/2^128) + δ)

variable {α β : Type} [Fintype α] (p : Profile) (encode : ℤ → α) (n g : ℕ)
  (post : (Fin n → α) → List Bool → Option β)

private theorem expand (hi : IndexedLaw) (r : ℕ) (y : Option β) :
    stage p encode n g r post y =
      extension p encode n (r+1) none * PMF.pure none y +
      ∑' v, extension p encode n (r+1) (some v) *
        ((BitString.uniformList g).map (post v)) y := by
  let f := fun t : Option (Fin n → α) × List Bool => t.1.bind (post · t.2)
  change (PMF.map (f ∘ indexed p encode n g r) _) y = _
  rw [← PMF.map_comp, hi.2.1, separate, PMF.map_bind, PMF.bind_apply, splitOption]
  simp only [PMF.map_comp, Function.comp_def, f, Option.bind_none, Option.bind_some]
  rw [show (BitString.uniformList g).map (fun _ => (none : Option β)) = PMF.pure none
    from PMF.map_const _ _]

private theorem abort (hi : IndexedLaw) (r : ℕ) :
    stage p encode n g r post none =
      extension p encode n (r+1) none +
      ∑' v, extension p encode n (r+1) (some v) *
        ((BitString.uniformList g).map (post v)) none := by
  rw [expand p encode n g post hi r, PMF.pure_apply, ite_eq_left rfl, mul_one]

theorem stage_upper (hi : IndexedLaw) (r : ℕ)
    (δ : ℝ≥0∞) (h : ∀ v, extension p encode n (r+1) (some v) ≠ 0 →
      ((BitString.uniformList g).map (post v)) none ≤ δ) :
    stage p encode n g r post none ≤ extension p encode n (r+1) none + δ := by
  rw [abort p encode n g post hi r]
  apply add_le_add le_rfl
  let q := extension p encode n (r+1)
  have hc := q.tsum_coe
  rw [splitOption] at hc
  have hs : (∑' v, q (some v)) ≤ 1 := hc ▸ le_add_self
  calc
    _ ≤ ∑' v, q (some v) * δ := by
      refine tsum_le_tsum fun v => ?_
      by_cases hv : q (some v) = 0
      · change q (some v) * _ ≤ q (some v) * _
        rw [hv, zero_mul, zero_mul]
      · exact mul_le_mul_right (h v hv) _
    _ ≤ δ := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left hs δ).trans (one_mul _).le

theorem stage_law : StageLaw := by
  have hw := word_law
  have hi := indexed_law
  intro α β _ encode n g post p hp
  obtain ⟨he,ho⟩ := hw α encode
  obtain ⟨_,hm,hs,hf⟩ := he p hp
  have low (r : ℕ) : extension p encode n (r+1) none ≤ stage p encode n g r post none := by
    rw [abort p encode n g post hi r]
    exact le_self_add
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r y
    rw [expand p encode n g post hi r, expand p encode n g post hi 0]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [hs, hs n (0+1) v, mul_assoc]
    simp [scale]
  · intro r
    rw [← hm n (r+1)]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (low r)
  · rintro rfl rfl
    exact ho.trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (low 0))
  · intro δ hn h
    refine (stage_upper p encode n g post hi 4 δ h).trans (add_le_add ?_ le_rfl)
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hf n hn)

end

#print axioms block_law
#print axioms indexed_law
#print axioms stage_law

end
end AdvancedEncryption.ExpLUT.Practical.Extension
