import PE.ExpLUT.ReductionComponent

/-!
# The reduction's own coins

The reduction draws its own randomness from the selection coins `cs` (`Red.selView`): `B⁽²⁾`,
`H⁽²⁾`, `d₂` with `unifRing`, the flooding errors with `floodRingOf`, and the programming bits.
This file computes the law of `selView` on fair coins (`selView_law`: the blocks of coins are
independent, `coins_map_famOf`, `coins_map_zr`) and bounds the distance of the reduction's view
`red` (exactly uniform `B⁽²⁾`, `H⁽²⁾`, `d₂`) to the view the reduction computes from its coins
(`closeTo_red_redView`), at `(|BCol| + |J| |Col| + 1) N / 2^K`.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Hide

open SigabaNeo SigabaNeo.Lattices Cslib Cslib.Probability Dim Arch Samplers Red
open scoped ENNReal

/-! ### Complete enumerations -/

/-- `l` lists every element of `ι` exactly once. -/
def Enum {ι : Type} (l : List ι) : Prop := l.Nodup ∧ ∀ i, i ∈ l

theorem enum_fins (n : ℕ) : Enum (fins n) := ⟨List.nodup_finRange n, List.mem_finRange⟩

theorem enum_prodL {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : Enum l₁) (h₂ : Enum l₂) :
    Enum (prodL l₁ l₂) := by
  refine ⟨?_, fun p => ?_⟩
  · unfold prodL
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => h₂.1.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine h₁.1.pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨_, -, rfl⟩ := hp
    obtain ⟨_, -, h⟩ := hq
    exact hab (Prod.mk.inj h).1.symm
  · simp only [prodL, List.mem_flatMap, List.mem_map]
    exact ⟨p.1, h₁.2 _, p.2, h₂.2 _, rfl⟩

theorem enum_sum {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : Enum l₁) (h₂ : Enum l₂) :
    Enum (l₁.map Sum.inl ++ l₂.map Sum.inr) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.1.map Sum.inl_injective, h₂.1.map Sum.inr_injective, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, rfl⟩ := hb
    simp
  · rcases p with a | b
    · simp [h₁.2 a]
    · simp [h₂.2 b]

/-- The enumeration `l` as an equivalence: an element goes to its index. -/
def enumEquiv {ι : Type} [BEq ι] [LawfulBEq ι] (l : List ι) (h : Enum l) : ι ≃ Fin l.length where
  toFun i := ⟨l.idxOf i, List.idxOf_lt_length_of_mem (h.2 i)⟩
  invFun j := l[j]
  left_inv i := List.getElem_idxOf _
  right_inv j := Fin.ext (h.1.idxOf_getElem _ _)

section Lists

variable (D : Dims) (κ : ℕ)

theorem enum_cols (τ : ℕ) : Enum (cols τ) := enum_prodL (enum_fins 2) (enum_fins τ)

theorem enum_bcols : Enum (bcols D) := enum_sum (enum_fins _) (enum_fins _)

theorem enum_jhs : Enum (jhs D) := enum_prodL (enum_fins _) (enum_fins 2)

theorem enum_hcoords : Enum (hcoords D) := enum_prodL (enum_jhs D) (enum_cols _)

theorem enum_digs : Enum (digs D) := by
  have h := enum_prodL (enum_cols (setting D).τ) (enum_prodL (enum_fins 2) (enum_fins (setting D).τ))
  refine ⟨h.1.map fun a b hab => ?_, fun d => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    subst h1 h2 h3; rfl
  · obtain ⟨r, j, i⟩ := d
    exact List.mem_map.mpr ⟨(j, r, i), h.2 _, rfl⟩

theorem enum_eautL : Enum (eautL D) :=
  enum_prodL (enum_fins _) (enum_prodL (enum_digs D) (enum_cols _))

theorem enum_einL : Enum (einL D κ) := enum_prodL (enum_fins _) (enum_cols _)

theorem enum_edinL : Enum (edinL D κ) :=
  enum_prodL (enum_fins _) (enum_prodL (enum_digs D) (enum_cols _))

theorem prL_eq : prL D κ = (einL D κ).map Sum.inl ++ ((cols (setting D).τ).map Sum.inl ++
    ((edinL D κ).map Sum.inl ++ (eautL D).map Sum.inr).map Sum.inr).map Sum.inr := by
  simp only [prL, List.map_append, List.map_map, List.append_assoc]
  rfl

theorem enum_prL : Enum (prL D κ) := by
  rw [prL_eq]
  exact enum_sum (enum_einL D κ) (enum_sum (enum_cols _)
    (enum_sum (enum_edinL D κ) (enum_eautL D)))

end Lists

/-! ### Blocks of coins -/

section Blocks

theorem blk_eq_block (cs : List Bool) (j k : ℕ) (h : j * k + k ≤ cs.length) :
    blk cs (j * k) k = block k cs j := by
  unfold blk block
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, bit]
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mul_comm]; omega)]
    simp only [Option.getD_some]
    congr 1
    ring

theorem blk_take (cs : List Bool) {o r n : ℕ} (h : o + r ≤ n) :
    blk (cs.take n) o r = blk cs o r := by
  unfold blk
  rw [List.drop_take, List.take_take]
  congr 1
  omega

variable {ι α : Type} [DecidableEq ι]

theorem famOf_take {l : List ι} (hl : ∀ i, i ∈ l) {k n : ℕ} (hn : l.length * k ≤ n)
    (g : List Bool → α) (cs : List Bool) : famOf l k g (cs.take n) = famOf l k g cs := by
  funext i
  unfold famOf
  have := List.idxOf_lt_length_of_mem (hl i)
  rw [blk_take]
  have : (l.idxOf i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right _ this
  nlinarith

theorem famOf_take_drop {l : List ι} (hl : ∀ i, i ∈ l) {k off n : ℕ}
    (hn : off + l.length * k ≤ n) (g : List Bool → α) (cs : List Bool) :
    famOf l k g ((cs.take n).drop off) = famOf l k g (cs.drop off) := by
  rw [List.drop_take]
  exact famOf_take hl (by omega) g _

/-- **The blocks of a complete enumeration are independent.** -/
theorem coins_map_famOf [Fintype ι] [Finite α] (l : List ι) (hl : Enum l) (k : ℕ)
    (g : List Bool → α) :
    (coins (l.length * k)).map (famOf l k g) = PMF.pi fun _ : ι => (coins k).map g := by
  rw [← coins_map_blocksE (enumEquiv l hl) k g]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun cs hcs => ?_
  have hlen := BitString.length_of_mem_support_uniformList hcs
  funext i
  unfold famOf
  congr 1
  have := List.idxOf_lt_length_of_mem (hl.2 i)
  refine blk_eq_block cs _ _ ?_
  have : (l.idxOf i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right _ this
  nlinarith

/-- **Splitting fair coins**: a prefix and the rest are independent. -/
theorem coins_split {γ : Type} (a b : ℕ) (F : List Bool → List Bool → γ) :
    (coins (a + b)).map (fun cs => F (cs.take a) (cs.drop a)) =
      (coins a).bind fun s => (coins b).map (F s) := by
  have h := BitString.uniformList_bind_split a b fun s t => PMF.pure (F s t)
  simp only [← PMF.bind_pure_comp] at h ⊢
  exact h

/-- **One more block of coins**: a function of the prefix and a function of the rest. -/
theorem coins_step {β γ : Type} (X a : ℕ) (P : List Bool → β) (Q : List Bool → γ)
    (Q' : List Bool → γ) (hP : ∀ s, P (s.take X) = P s) (hQ : ∀ s, Q s = Q' (s.drop X)) :
    (coins (X + a)).map (fun s => (P s, Q s)) =
      ((coins X).map P).bind fun p => ((coins a).map Q').map fun q => (p, q) := by
  have e : (fun s => (P s, Q s)) = fun s => (fun u v => (P u, Q' v)) (s.take X) (s.drop X) := by
    funext s; dsimp only; rw [hP, hQ]
  refine (congrArg (fun f => PMF.map f (coins (X + a))) e).trans
    ((coins_split X a fun u v => (P u, Q' v)).trans ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

end Blocks

/-! ### Independent families -/

theorem pi_curry {α β γ : Type} [Fintype α] [Fintype β] [Finite γ] (d : PMF γ) :
    (PMF.pi fun _ : α × β => d).map (fun v a b => v (a, b)) =
      PMF.pi fun _ : α => PMF.pi fun _ : β => d := by
  classical
  ext w
  rw [PMF.map_apply, tsum_eq_single (fun p => w p.1 p.2)]
  · split_ifs with hc
    · rw [PMF.pi_apply, PMF.pi_apply, Fintype.prod_prod_type]
      simp only [PMF.pi_apply]
    · exact absurd rfl hc
  · intro v hv
    split_ifs with h
    · exact absurd (by funext p; rw [h]) hv
    · rfl

/-- **The programming bits**: blocks of `m` coins read bit by bit through an enumeration. -/
theorem coins_map_zr {ι : Type} [Fintype ι] [BEq ι] [LawfulBEq ι] (l : List ι) (hl : Enum l) (m : ℕ) :
    (coins (l.length * m)).map (fun z (i : ι) (w : Fin m) => z.getD (l.idxOf i * m + w) false) =
      PMF.pi fun _ : ι => PMF.uniformOfFintype (Fin m → Bool) := by
  have h := coins_map_blocksE (enumEquiv l hl) m fun z (w : Fin m) => z.getD w false
  have hu : (coins m).map (fun z (w : Fin m) => z.getD w false) =
      PMF.uniformOfFintype (Fin m → Bool) := by
    rw [coins_eq, PMF.map_comp]
    convert PMF.map_id (PMF.uniformOfFintype (Fin m → Bool)) using 2
    funext b w
    simp [List.getD_eq_getElem?_getD]
  rw [hu] at h
  rw [← h]
  congr 1
  funext z i w
  simp only [block, List.getD_eq_getElem?_getD, List.getElem?_ofFn, w.isLt, ↓reduceDIte,
    Option.getD_some, bit]
  show _ = (z[m * l.idxOf i + ↑w]?).getD false
  rw [mul_comm]

/-! ### The selection coins, part by part -/

section Sel

variable (D : Dims) (κ f : ℕ)

/-- `B⁽²⁾` from the coins. -/
def c1 (s : List Bool) : BCol (Wb D) (setting D).τ → Rg D := famOf (bcols D) (rb D) (unifRing D) s
/-- `H⁽²⁾` from the coins. -/
def c2 (s : List Bool) : Jh D → Col (setting D).τ → Rg D :=
  fun k c => famOf (hcoords D) (rb D) (unifRing D) (s.drop (offH D)) (k, c)
/-- `d₂` from the coins. -/
def c3 (s : List Bool) : Rg D := unifRing D (blk s (offD D) (rb D))
/-- The flooding errors of `c^aut` from the coins. -/
def c4 (s : List Bool) : Fin (setting D).b → Dig (setting D).τ → Col (setting D).τ → Rg D :=
  fun t d c => famOf (eautL D) (D.N * f) (floodRingOf D f) (s.drop (offEa D f)) (t, d, c)
/-- The flooding errors of the bottom rows of `C^in` from the coins. -/
def c5 (s : List Bool) : Pos κ → Col (setting D).τ → Rg D :=
  fun t c => famOf (einL D κ) (D.N * f) (floodRingOf D f) (s.drop (offEi D f)) (t, c)
/-- The flooding errors of `c^in` from the coins. -/
def c6 (s : List Bool) : Pos κ → Dig (setting D).τ → Col (setting D).τ → Rg D :=
  fun t d c => famOf (edinL D κ) (D.N * f) (floodRingOf D f) (s.drop (offEd D κ f)) (t, d, c)
/-- The flooding errors of `c^0` from the coins. -/
def c7 (s : List Bool) : Col (setting D).τ → Rg D :=
  famOf (cols (setting D).τ) (D.N * f) (floodRingOf D f) (s.drop (offE0 D κ f))
/-- The programming bits from the coins. -/
def cz (s : List Bool) : PrI (setting D) (Pos κ) → Wb D → Bool :=
  fun i w => (s.drop (offZ D κ f)).getD ((prL D κ).idxOf i * D.mb + w.val) false

theorem selView_eq (cs : List Bool) :
    selView D κ f cs = (c1 D cs, c2 D cs, c3 D cs, (c4 D f cs, c5 D κ f cs, c6 D κ f cs,
      c7 D κ f cs), cz D κ f cs) := rfl

theorem offH_le : offH D ≤ offD D := Nat.le_add_right _ _
theorem offD_le : offD D ≤ offEa D f := Nat.le_add_right _ _
theorem offEa_le : offEa D f ≤ offEi D f := Nat.le_add_right _ _
theorem offEi_le : offEi D f ≤ offEd D κ f := Nat.le_add_right _ _
theorem offEd_le : offEd D κ f ≤ offE0 D κ f := Nat.le_add_right _ _
theorem offE0_le : offE0 D κ f ≤ offZ D κ f := Nat.le_add_right _ _

variable {D κ f}

theorem c1_take {X : ℕ} (h : offH D ≤ X) (s : List Bool) : c1 D (s.take X) = c1 D s :=
  famOf_take (enum_bcols D).2 h _ _

theorem c2_take {X : ℕ} (h : offD D ≤ X) (s : List Bool) : c2 D (s.take X) = c2 D s := by
  unfold c2
  rw [famOf_take_drop (enum_hcoords D).2 h]

theorem c3_take {X : ℕ} (h : offEa D f ≤ X) (s : List Bool) : c3 D (s.take X) = c3 D s := by
  unfold c3
  rw [blk_take _ h]

theorem c4_take {X : ℕ} (h : offEi D f ≤ X) (s : List Bool) : c4 D f (s.take X) = c4 D f s := by
  unfold c4
  rw [famOf_take_drop (enum_eautL D).2 h]

theorem c5_take {X : ℕ} (h : offEd D κ f ≤ X) (s : List Bool) :
    c5 D κ f (s.take X) = c5 D κ f s := by
  unfold c5
  rw [famOf_take_drop (enum_einL D κ).2 h]

theorem c6_take {X : ℕ} (h : offE0 D κ f ≤ X) (s : List Bool) :
    c6 D κ f (s.take X) = c6 D κ f s := by
  unfold c6
  rw [famOf_take_drop (enum_edinL D κ).2 h]

theorem c7_take {X : ℕ} (h : offZ D κ f ≤ X) (s : List Bool) :
    c7 D κ f (s.take X) = c7 D κ f s := by
  unfold c7
  rw [famOf_take_drop (enum_cols _).2 h]

end Sel

/-! ### The flooding law, part by part -/

section Flood

theorem pi_curry3 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Finite δ] (d : PMF δ) :
    (PMF.pi fun _ : α × β × γ => d).map (fun e a b c => e (a, b, c)) =
      (PMF.pi fun _ : α × β => PMF.pi fun _ : γ => d).map (fun e a b => e (a, b)) := by
  rw [pi_curry]
  have h := congrArg (PMF.map fun (g : α → β × γ → δ) a b c => g a (b, c))
    (pi_curry (α := α) (β := β × γ) d)
  rw [PMF.map_comp] at h
  refine h.trans ?_
  rw [← Cslib.Probability.PMF.pi_map (fun _ : α => PMF.pi fun _ : β × γ => d)
    (fun _ (h : β × γ → δ) b c => h (b, c)), pi_curry]

variable {R : Type} [CommRing R] [Fintype R] {S : Setting R} {Pos : Type} [Fintype Pos]

/-- **`floodLaw` with every family read from a product index.** -/
theorem floodLaw_eq (χ : PMF R) :
    floodLaw S Pos χ =
      ((PMF.pi fun _ : Fin S.b × Dig S.τ × Col S.τ => χ).map fun e t d c => e (t, d, c)).bind
        fun eaut => ((PMF.pi fun _ : Pos × Col S.τ => χ).map fun e t c => e (t, c)).bind
        fun ein => ((PMF.pi fun _ : Pos × Dig S.τ × Col S.τ => χ).map
          fun e t d c => e (t, d, c)).bind
        fun edin => (iidLaw χ (Col S.τ)).map fun e0 => (eaut, ein, edin, e0) := by
  rw [pi_curry, pi_curry3, pi_curry3]
  simp only [floodLaw, iidFam, iidLaw, PMF.bind_map, Function.comp_def]

end Flood

/-! ### The law of the selection coins -/

section Law

variable (D : Dims) (κ f : ℕ)

/-- The flooding law of `f` coins per coefficient. -/
noncomputable abbrev χc : PMF (Rg D) := (coins (D.N * f)).map (floodRingOf D f)

/-- The law of `H⁽²⁾` from the coins. -/
noncomputable def lawH : PMF (Jh D → Col (setting D).τ → Rg D) :=
  (PMF.pi fun _ : Jh D × Col (setting D).τ => unifRingLaw D).map fun H k c => H (k, c)

/-- The type of the reduction's own randomness. -/
abbrev Own := (BCol (Wb D) (setting D).τ → Rg D) × (Jh D → Col (setting D).τ → Rg D) × Rg D ×
  FloodV (setting D) (Pos κ) × (PrI (setting D) (Pos κ) → Wb D → Bool)

/-- **The law of the selection coins**: `B⁽²⁾`, `H⁽²⁾`, `d₂` with `unifRingLaw`, the flooding
errors, the programming bits. -/
noncomputable def selLaw : PMF (Own D κ) :=
  (PMF.pi fun _ : BCol (Wb D) (setting D).τ => unifRingLaw D).bind fun B2 =>
  (lawH D).bind fun H2 => (unifRingLaw D).bind fun d2 =>
  (floodLaw (setting D) (Pos κ) (χc D f)).bind fun fl =>
  (zrLaw (setting D) (Wb D) (Pos κ)).map fun zr => (B2, H2, d2, fl, zr)

/-- The same with exactly uniform `B⁽²⁾`, `H⁽²⁾`, `d₂` and the flooding law `χ`, as `red` draws
them. -/
noncomputable def ownLaw (χ : PMF (Rg D)) : PMF (Own D κ) :=
  (PMF.uniformOfFintype (BCol (Wb D) (setting D).τ → Rg D)).bind fun B2 =>
  (PMF.uniformOfFintype (Jh D → Col (setting D).τ → Rg D)).bind fun H2 =>
  (PMF.uniformOfFintype (Rg D)).bind fun d2 =>
  (floodLaw (setting D) (Pos κ) χ).bind fun fl =>
  (zrLaw (setting D) (Wb D) (Pos κ)).map fun zr => (B2, H2, d2, fl, zr)

theorem law_c2 :
    (coins ((hcoords D).length * rb D)).map
        (fun t k c => famOf (hcoords D) (rb D) (unifRing D) t (k, c)) = lawH D := by
  have h : (coins ((hcoords D).length * rb D)).map (famOf (hcoords D) (rb D) (unifRing D)) =
      PMF.pi fun _ : Jh D × Col (setting D).τ => unifRingLaw D :=
    coins_map_famOf _ (enum_hcoords D) _ _
  rw [lawH, ← h, PMF.map_comp]
  rfl

theorem law_c3 : (coins (rb D)).map (fun t => unifRing D (t.take (rb D))) = unifRingLaw D :=
  Cslib.Probability.PMF.map_congr_on_support _ _ _ fun t ht => by
    rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList ht).le]

theorem law_c4 :
    (coins ((eautL D).length * (D.N * f))).map
        (fun t t' d c => famOf (eautL D) (D.N * f) (floodRingOf D f) t (t', d, c)) =
      (PMF.pi fun _ : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ => χc D f).map
        fun e t d c => e (t, d, c) := by
  have h : (coins ((eautL D).length * (D.N * f))).map (famOf (eautL D) (D.N * f) (floodRingOf D f)) =
      PMF.pi fun _ : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ => χc D f :=
    coins_map_famOf _ (enum_eautL D) _ _
  rw [← h, PMF.map_comp]
  rfl

theorem law_c5 :
    (coins ((einL D κ).length * (D.N * f))).map
        (fun t t' c => famOf (einL D κ) (D.N * f) (floodRingOf D f) t (t', c)) =
      (PMF.pi fun _ : Pos κ × Col (setting D).τ => χc D f).map fun e t c => e (t, c) := by
  have h : (coins ((einL D κ).length * (D.N * f))).map (famOf (einL D κ) (D.N * f) (floodRingOf D f)) =
      PMF.pi fun _ : Pos κ × Col (setting D).τ => χc D f :=
    coins_map_famOf _ (enum_einL D κ) _ _
  rw [← h, PMF.map_comp]
  rfl

theorem law_c6 :
    (coins ((edinL D κ).length * (D.N * f))).map
        (fun t t' d c => famOf (edinL D κ) (D.N * f) (floodRingOf D f) t (t', d, c)) =
      (PMF.pi fun _ : Pos κ × Dig (setting D).τ × Col (setting D).τ => χc D f).map
        fun e t d c => e (t, d, c) := by
  have h : (coins ((edinL D κ).length * (D.N * f))).map (famOf (edinL D κ) (D.N * f) (floodRingOf D f)) =
      PMF.pi fun _ : Pos κ × Dig (setting D).τ × Col (setting D).τ => χc D f :=
    coins_map_famOf _ (enum_edinL D κ) _ _
  rw [← h, PMF.map_comp]
  rfl

theorem law_c7 :
    (coins ((cols (setting D).τ).length * (D.N * f))).map
        (famOf (cols (setting D).τ) (D.N * f) (floodRingOf D f)) =
      iidLaw (χc D f) (Col (setting D).τ) :=
  coins_map_famOf _ (enum_cols _) _ _

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem law_cz :
    (coins ((prL D κ).length * D.mb)).map
        (fun z (i : PrI (setting D) (Pos κ)) (w : Wb D) => z.getD ((prL D κ).idxOf i * D.mb + w.val) false) =
      zrLaw (setting D) (Wb D) (Pos κ) :=
  coins_map_zr _ (enum_prL D κ) D.mb

/-- **The law of the selection coins.** -/
theorem selView_law : (coins (selN D κ f)).map (selView D κ f) = selLaw D κ f := by
  have s2 : (coins (offD D)).map (fun s => (c1 D s, c2 D s)) = _ :=
    coins_step (offH D) ((hcoords D).length * rb D) (c1 D) (c2 D)
      (fun t k c => famOf (hcoords D) (rb D) (unifRing D) t (k, c)) (c1_take le_rfl) fun _ => rfl
  have s3 : (coins (offEa D f)).map (fun s => ((c1 D s, c2 D s), c3 D s)) = _ :=
    coins_step (offD D) (rb D) _ (c3 D) (fun t => unifRing D (t.take (rb D)))
      (fun s => by rw [c1_take (offH_le D), c2_take le_rfl]) fun _ => rfl
  have s4 : (coins (offEi D f)).map
      (fun s => (((c1 D s, c2 D s), c3 D s), c4 D f s)) = _ :=
    coins_step (offEa D f) ((eautL D).length * (D.N * f)) _ (c4 D f)
      (fun t t' d c => famOf (eautL D) (D.N * f) (floodRingOf D f) t (t', d, c))
      (fun s => by
        rw [c1_take ((offH_le D).trans (offD_le D f)), c2_take (offD_le D f), c3_take le_rfl])
      fun _ => rfl
  have s5 : (coins (offEd D κ f)).map
      (fun s => ((((c1 D s, c2 D s), c3 D s), c4 D f s), c5 D κ f s)) = _ :=
    coins_step (offEi D f) ((einL D κ).length * (D.N * f)) _ (c5 D κ f)
      (fun t t' c => famOf (einL D κ) (D.N * f) (floodRingOf D f) t (t', c))
      (fun s => by
        rw [c1_take ((offH_le D).trans ((offD_le D f).trans (offEa_le D f))),
          c2_take ((offD_le D f).trans (offEa_le D f)), c3_take (offEa_le D f), c4_take le_rfl])
      fun _ => rfl
  have s6 : (coins (offE0 D κ f)).map
      (fun s => (((((c1 D s, c2 D s), c3 D s), c4 D f s), c5 D κ f s), c6 D κ f s)) = _ :=
    coins_step (offEd D κ f) ((edinL D κ).length * (D.N * f)) _ (c6 D κ f)
      (fun t t' d c => famOf (edinL D κ) (D.N * f) (floodRingOf D f) t (t', d, c))
      (fun s => by
        have h1 := (offEa_le D f).trans (offEi_le D κ f)
        rw [c1_take ((offH_le D).trans ((offD_le D f).trans h1)),
          c2_take ((offD_le D f).trans h1), c3_take h1, c4_take (offEi_le D κ f),
          c5_take le_rfl])
      fun _ => rfl
  have s7 : (coins (offZ D κ f)).map
      (fun s => ((((((c1 D s, c2 D s), c3 D s), c4 D f s), c5 D κ f s), c6 D κ f s),
        c7 D κ f s)) = _ :=
    coins_step (offE0 D κ f) ((cols (setting D).τ).length * (D.N * f)) _ (c7 D κ f)
      (famOf (cols (setting D).τ) (D.N * f) (floodRingOf D f))
      (fun s => by
        have h2 := (offEi_le D κ f).trans (offEd_le D κ f)
        have h1 := (offEa_le D f).trans h2
        rw [c1_take ((offH_le D).trans ((offD_le D f).trans h1)),
          c2_take ((offD_le D f).trans h1), c3_take h1, c4_take h2,
          c5_take (offEd_le D κ f), c6_take le_rfl])
      fun _ => rfl
  have s8 : (coins (selN D κ f)).map
      (fun s => (((((((c1 D s, c2 D s), c3 D s), c4 D f s), c5 D κ f s), c6 D κ f s),
        c7 D κ f s), cz D κ f s)) = _ :=
    coins_step (offZ D κ f) ((prL D κ).length * D.mb) _ (cz D κ f)
      (fun z (i : PrI (setting D) (Pos κ)) (w : Wb D) =>
        z.getD ((prL D κ).idxOf i * D.mb + w.val) false)
      (fun s => by
        have h3 := (offEd_le D κ f).trans (offE0_le D κ f)
        have h2 := (offEi_le D κ f).trans h3
        have h1 := (offEa_le D f).trans h2
        rw [c1_take ((offH_le D).trans ((offD_le D f).trans h1)),
          c2_take ((offD_le D f).trans h1), c3_take h1, c4_take h2, c5_take h3,
          c6_take (offE0_le D κ f), c7_take le_rfl])
      fun _ => rfl
  rw [s7] at s8
  rw [s6] at s8
  rw [s5] at s8
  rw [s4] at s8
  rw [s3] at s8
  rw [s2] at s8
  rw [law_c2, law_c3, law_c4, law_c5, law_c6, law_c7, law_cz] at s8
  have e : selView D κ f = (fun p : _ × _ => (p.1.1.1.1.1.1.1, p.1.1.1.1.1.1.2, p.1.1.1.1.1.2,
      (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2), p.2)) ∘
      (fun s => (((((((c1 D s, c2 D s), c3 D s), c4 D f s), c5 D κ f s), c6 D κ f s),
        c7 D κ f s), cz D κ f s)) := rfl
  rw [e, ← PMF.map_comp, s8, selLaw, floodLaw_eq]
  have h1 : (coins (offH D)).map (c1 D) = PMF.pi fun _ => unifRingLaw D :=
    coins_map_famOf (bcols D) (enum_bcols D) (rb D) (unifRing D)
  rw [h1]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

end Law

/-! ### The reduction's view from its coins -/

section Close

variable (D : Dims) (κ f : ℕ)

/-- **The uniform ring elements of the reduction**: its own randomness drawn from the coins is
within `(|BCol| + |J| |Col| + 1) N / 2^K` of the exactly uniform one. -/
theorem closeTo_own : CloseTo (ownLaw D κ (χc D f)) (selLaw D κ f)
    (Fintype.card (BCol (Wb D) (setting D).τ) * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) +
      (Fintype.card (Jh D × Col (setting D).τ) * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) +
        D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹)) := by
  have hH : CloseTo (PMF.uniformOfFintype (Jh D → Col (setting D).τ → Rg D)) (lawH D)
      (Fintype.card (Jh D × Col (setting D).τ) * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹)) := by
    have h := (closeTo_unifFamLaw D (Jh D × Col (setting D).τ)).map
      (fun (H : Jh D × Col (setting D).τ → Rg D) k c => H (k, c))
    have hu : (PMF.uniformOfFintype (Jh D × Col (setting D).τ → Rg D)).map
        (fun H k c => H (k, c)) = PMF.uniformOfFintype (Jh D → Col (setting D).τ → Rg D) :=
      Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.curry _ _ _)
    rw [hu] at h
    exact h.symm
  exact (closeTo_unifFamLaw D _).symm.bind fun _ _ => hH.bind fun _ _ =>
    (closeTo_unifRingLaw D).symm.bind_left _

theorem red_eq (M : HelperMap (setting D) (Jh D)) (w : ℕ) (χ : PMF (Rg D)) (x : Pos κ → ℕ)
    (inst : CircInst (setting D) (Wb D) (Jh D)) :
    red M w χ x inst = (ownLaw D κ χ).map fun v =>
      view2 M w (redPub inst v.1 v.2.1 v.2.2.1) x v.2.2.2.2 (redCore inst v.1 v.2.1 v.2.2.1)
        v.2.2.2.1 := by
  simp only [red, ownLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **The reduction's view from its coins** is within `(|BCol| + |J| |Col| + 1) N / 2^K` of the
view `red` with exactly uniform `B⁽²⁾`, `H⁽²⁾`, `d₂`. -/
theorem closeTo_red_redView (w : ℕ) (x : Pos κ → ℕ) (inst : CircInst (setting D) (Wb D) (Jh D)) :
    CloseTo (red (helperMap D) w (χc D f) x inst)
      ((coins (selN D κ f)).map (redView D κ w f inst x))
      (Fintype.card (BCol (Wb D) (setting D).τ) * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) +
        (Fintype.card (Jh D × Col (setting D).τ) * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) +
          D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹)) := by
  rw [red_eq]
  have e : redView D κ w f inst x = (fun v : Own D κ =>
      view2 (helperMap D) w (redPub inst v.1 v.2.1 v.2.2.1) x v.2.2.2.2
        (redCore inst v.1 v.2.1 v.2.2.1) v.2.2.2.1) ∘ selView D κ f := rfl
  rw [e, ← PMF.map_comp, selView_law]
  exact (closeTo_own D κ f).map _

end Close

end AdvancedCryptography.ExpLUT.Hide
