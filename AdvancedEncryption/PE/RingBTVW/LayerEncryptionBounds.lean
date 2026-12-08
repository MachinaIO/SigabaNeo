import PE.RingBTVW.LayerEncryption
import PE.RingBTVW.Prog.EncCostT
import SigabaNeoStd.Machines.Prog.WeightedPolynomial

/-! Symbolic clock bound for the growing-layer ciphertext computation. -/
namespace AdvancedEncryption.RingBTVW.LayerProgram.Encryption

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open AdvancedEncryption.RingBTVW.Prog

variable {N K k : ℕ} (n : ℕ) (hk : 2^K < 2^k) (c : Conf N K k)

local instance boundsAttributeEnum : Enum (paramsAt (N := N) n hk).Attr := inferInstanceAs (Enum (Input n))
local instance boundsIndexEnum : Enum (paramsAt (N := N) n hk).ctBits.Index :=
  inferInstanceAs (Enum (Fin 2 × Fresh.Col k × Fin k × Fin N))

def environment (G : ℕ) : List ℕ :=
  [G, N, K, k, c.d, nTrap k, rowCount (N := N) n hk, 8*n, k-K, N*K-K]

set_option maxHeartbeats 4000000 in
/-- The templates fit the abstract store `σE`. -/
private theorem le_bnd_σE (G : ℕ) (ℓ : Fin 120 → ℕ) (hG : ∀ j, ℓ j ≤ G)
    (htm : ∀ p ∈ templates n hk c, ∀ j : Fin 120, e120 j = p.1 → ℓ j ≤ p.2) :
    ℓ ≤ bnd (environment n hk c G) σE := by
  intro ⟨v, hv⟩
  show ℓ ⟨v, hv⟩ ≤ pEval (environment n hk c G) (aGet σE v)
  by_cases h : v < 13 ∨ 39 ≤ v
  · rw [aGet_σE_top v h hv, pEval_of_isTop rfl]
    exact hG _
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at htm
  obtain ⟨-, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := htm
  interval_cases v <;>
    (first
      | refine (h13 _ rfl).trans (le_of_eq ?_)
      | refine (h14 _ rfl).trans (le_of_eq ?_)
      | refine (h15 _ rfl).trans (le_of_eq ?_)
      | refine (h16 _ rfl).trans (le_of_eq ?_)
      | refine (h17 _ rfl).trans (le_of_eq ?_)
      | refine (h18 _ rfl).trans (le_of_eq ?_)
      | refine (h19 _ rfl).trans (le_of_eq ?_)
      | refine (h20 _ rfl).trans (le_of_eq ?_)
      | refine (h21 _ rfl).trans (le_of_eq ?_)
      | refine (h22 _ rfl).trans (le_of_eq ?_)
      | refine (h23 _ rfl).trans (le_of_eq ?_)
      | refine (h24 _ rfl).trans (le_of_eq ?_)
      | refine (h25 _ rfl).trans (le_of_eq ?_)
      | refine (h26 _ rfl).trans (le_of_eq ?_)
      | refine (h27 _ rfl).trans (le_of_eq ?_)
      | refine (h28 _ rfl).trans (le_of_eq ?_)
      | refine (h29 _ rfl).trans (le_of_eq ?_)
      | refine (h30 _ rfl).trans (le_of_eq ?_)
      | refine (h31 _ rfl).trans (le_of_eq ?_)
      | refine (h32 _ rfl).trans (le_of_eq ?_)
      | refine (h33 _ rfl).trans (le_of_eq ?_)
      | refine (h34 _ rfl).trans (le_of_eq ?_)
      | refine (h35 _ rfl).trans (le_of_eq ?_)
      | refine (h36 _ rfl).trans (le_of_eq ?_)
      | refine (h37 _ rfl).trans (le_of_eq ?_)
      | refine (h38 _ rfl).trans (le_of_eq ?_)) <;>
    simp [aGet, σE, tmplE, mE, pEval, mEval, environment] <;> ring

/-- **The core from the templates**: framed on the tapes `0 … 119`, from tapes at most `G` with
the templates at their lengths, the core takes at most `(2 G + 3) · pEval (ρE G) wE` steps and
leaves every tape at most `G`. -/
theorem core_boundT (G : ℕ) (ℓ : Fin 124 → ℕ) (hG : ∀ i, ℓ i ≤ G)
    (htm : ∀ p ∈ templates n hk c, ℓ p.1 ≤ p.2) :
    timeBoundT (frame e120 (prog encCoreP)) ℓ ≤ (2 * G + 3) * pEval (environment n hk c G) wE ∧
      ∀ i, lenBoundT (frame e120 (prog encCoreP)) ℓ i ≤ G := by
  have hb := le_bnd_σE n hk c G (fun j => ℓ (e120 j)) (fun j => hG _)
    (fun p hp j hj => by rw [hj]; exact htm p hp)
  obtain ⟨-, h2, h3⟩ := bounds_of_check check_encCoreP (environment n hk c G) hb (fun j => hG _)
  refine ⟨h3, fun i => ?_⟩
  show embedF e120 ℓ (Prog.lenBoundT encCoreP fun j => ℓ (e120 j)) i ≤ G
  rcases embedF_cases e120 ℓ (Prog.lenBoundT encCoreP fun j => ℓ (e120 j)) i with
    ⟨-, h⟩ | ⟨j, -, h⟩
  · rw [h]; exact hG i
  · rw [h]; exact h2 j


private theorem template_nodup : ((templates n hk c).map Prod.fst).Nodup := by
  simp only [templates, List.map_cons, List.map_nil]
  decide

theorem ub_encTailT (G : ℕ) (hT : ∀ p ∈ templates n hk c, p.2 ≤ G) :
    UB (coreAndOutput n hk c) G (natLT (templates n hk c) G + ((2 * G + 3) * pEval (environment n hk c G) wE + appT G))
      (4 * G + 1) := by
  intro ℓ hℓ
  have u1 := ub_natL (templates n hk c) G hT (fun p hp => templates_ne n hk c p hp) ℓ hℓ
  have htm := natL_tmpl (templates n hk c) G ℓ hℓ hT (templates_ne n hk c) (template_nodup n hk c)
  have hc := core_boundT n hk c G _ u1.2 htm
  have u3 := ub_frameApP (k := 124) 122 0 123 121 G _ hc.2
  refine ⟨?_, u3.2⟩
  show timeBoundT (natL (templates n hk c)) ℓ + (timeBoundT (frame e120 (prog encCoreP)) _ +
    timeBoundT (frameApP 122 0 123 121) _) ≤ _
  exact Nat.add_le_add u1.1 (Nat.add_le_add hc.1 u3.1)

/-! ### The parser, additively

`ub_ufChunk` lets a chunk of `n` bits double the uniform bound (its loop is charged the uniform
bound `M` of rounds). Its counter has `n` bits, so the chunk adds at most `n` to the bound
(`ub_ufChunkT`), and the parser at most the sum of its chunks (`ub_encParsePT`). -/

def encS (Bχ : Bnd) (M : ℕ) : ℕ :=
  let S1 := M + (bCoins (N * K)).a + (bCoins (N * K)).s
  let S2 := S1 + (Bχ.count ((Enum.list (α := Fin c.d)).length * N)).a +
    (Bχ.count ((Enum.list (α := Fin c.d)).length * N)).s
  let S3 := S2 + (Bχ.count N).a + (Bχ.count N).s
  let S4 := S3 + (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).a +
    (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).s
  let S5 := S4 + (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).a +
    (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).s
  let S6 := S5 + ((bEntB N K).count (((8*n)*(2*k)*c.d))).a + ((bEntB N K).count (((8*n)*(2*k)*c.d))).s
  let S7 := S6 + ((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).a + ((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).s
  S7 + (Bχ.count N).a + (Bχ.count N).s

/-- The time of the samplers of `Enc`. -/
def encST (Bχ : Bnd) (M : ℕ) : ℕ :=
  let S1 := M + (bCoins (N * K)).a + (bCoins (N * K)).s
  let S2 := S1 + (Bχ.count ((Enum.list (α := Fin c.d)).length * N)).a +
    (Bχ.count ((Enum.list (α := Fin c.d)).length * N)).s
  let S3 := S2 + (Bχ.count N).a + (Bχ.count N).s
  let S4 := S3 + (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).a +
    (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).s
  let S5 := S4 + (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).a +
    (Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).s
  let S6 := S5 + ((bEntB N K).count (((8*n)*(2*k)*c.d))).a + ((bEntB N K).count (((8*n)*(2*k)*c.d))).s
  let S7 := S6 + ((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).a + ((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).s
  (bCoins (N * K)).T M M + ((Bχ.count ((Enum.list (α := Fin c.d)).length * N)).T S1 S1 +
    ((Bχ.count N).T S2 S2 + ((Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).T S3 S3 +
    ((Bχ.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).T S4 S4 +
    (((bEntB N K).count (((8*n)*(2*k)*c.d))).T S5 S5 + (((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).T S6 S6 +
    (Bχ.count N).T S7 S7))))))

def parseETv (n p n1 n2 n3 n4 M : ℕ) : ℕ :=
  dropCT p M + (ufCTT n1 M + (ufCTT n2 (M + n1) + (ufCTT n3 (M + n1 + n2) +
    (ufCTT n4 (M + n1 + n2 + n3) + ((2 * (M + n1 + n2 + n3 + n4 + 1) + 3) +
    (ufCTT (8*n) (M + n1 + n2 + n3 + n4) + ((2 * (M + n1 + n2 + n3 + n4 + (8*n) + 1) + 3) +
      ufCTT 1 (M + n1 + n2 + n3 + n4 + (8*n)))))))))

/-- The bound after the parser of `Enc` (counts as variables). -/
def parseEGv (n n1 n2 n3 n4 M : ℕ) : ℕ := M + n1 + n2 + n3 + n4 + (8*n) + 1

set_option maxRecDepth 100000 in
/-- **The parser of `Enc`, additively.** -/
theorem ub_encParsePT (header : List Bool) (M : ℕ)
    (h0 : 2 * header.length + 1 ≤ M)
    (h1 : (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)) ≤ M)
    (h2 : (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)) ≤ M)
    (h3 : (Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
      ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))) ≤ M)
    (h4 : N * K ≤ M) (h5 : (8*n) ≤ M) :
    UB (parseProgram n hk c header) M
      (parseETv n (2 * header.length + 1)
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)))
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)))
        ((Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
          ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))))
        (N * K) M)
      (parseEGv n
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)))
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)))
        ((Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
          ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))))
        (N * K) M) := by
  rw [parseProgram]
  refine (((ub_dropChunk _ M h0).mono le_rfl (show M + M * 0 ≤ M by omega)).seq <|
    (ub_ufChunkT 1 _ _ h1).seq <| (ub_ufChunkT 2 _ _ (by omega)).seq <|
    (ub_ufChunkT 3 _ _ (h3.trans (by omega))).seq <| (ub_ufChunkT 4 _ _ (by omega)).seq <|
    (ub_tailX 120 _).seq <| (ub_ufChunkT 5 _ _ (by omega)).seq <|
    (ub_tailX 120 _).seq (ub_ufChunkT 6 _ _ (by omega))).mono (le_of_eq rfl) (le_of_eq rfl)

/-- **The uniform bound of `encP`** with the additive parser and the per-tape bound of the core
(`P`: the bound after the parser, `G`: after the samplers). -/
theorem ub_encPT (header : List Bool) {X : ChiSampler c} (M : ℕ) (hpres : X.P.Preserves 6)
    (h0 : 2 * header.length + 1 ≤ M)
    (h1 : (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)) ≤ M)
    (h2 : (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)) ≤ M)
    (h3 : (Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
      ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))) ≤ M)
    (h4 : N * K ≤ M) (h5 : (8*n) ≤ M) {P T : ℕ}
    (hP : parseEGv n
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)))
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)))
        ((Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
          ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))))
        (N * K) M = P)
    (hT : parseETv n (2 * header.length + 1)
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin c.d)).length * (N * K)))
        ((Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * (N * K)))
        ((Enum.list (α := (paramsAt (N := N) n hk).Attr × (paramsAt (N := N) n hk).ctBits.Index)).length *
          ((Enum.list (α := Fin 1)).length * ((Enum.list (α := RingBTVW.Fresh.Col k)).length * (N * K))))
        (N * K) M = T)
    (s1 : (bCoins (N * K)).S₀ ≤ P)
    (s2 : (X.B.count ((Enum.list (α := Fin c.d)).length * N)).S₀ ≤ P)
    (s3 : (X.B.count N).S₀ ≤ P)
    (s4 : (X.B.count ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N)).S₀ ≤ P)
    (s6 : ((bEntB N K).count (((8*n)*(2*k)*c.d))).S₀ ≤ P)
    (s7 : ((bEntF K c.w).count ((rowCount (N := N) n hk * (2*k)*N))).S₀ ≤ P)
    (ht : ∀ p ∈ templates n hk c, p.2 ≤ encS n hk c X.B P) :
    UB (program n hk c header X) M (T + (encST n hk c X.B P +
      (natLT (templates n hk c) (encS n hk c X.B P) +
        ((2 * encS n hk c X.B P + 3) * pEval (environment n hk c (encS n hk c X.B P)) wE +
          appT (encS n hk c X.B P)))))
      (4 * encS n hk c X.B P + 1) := by
  subst hP hT
  rw [program]
  refine ((ub_encParsePT n hk c header M h0 h1 h2 h3 h4 h5).seq <|
    (ub_of_atb e7 (atbb_coinsF _) s1).seq <|
    (ub_of_atb e8 (atbb_repF X.atb hpres _) (by omega)).seq <|
    (ub_of_atb e9 (atbb_repF X.atb hpres _) (by omega)).seq <|
    (ub_of_atb e9 (atbb_repF X.atb hpres _) (by omega)).seq <|
    (ub_of_atb e9 (atbb_repF X.atb hpres _) (by omega)).seq <|
    (ub_of_atb e10 (atbb_repF (atbb_entB N K) (preserves6_entB N K) _) (by omega)).seq <|
    (ub_of_atb e11 (atbb_repF (atbb_entF K c.w) (preserves6_entF K c.w) _) (by omega)).seq <|
    (ub_of_atb e12 (atbb_repF X.atb hpres _) (by omega)).seq <|
    ub_encTailT n hk c _ ht).mono (le_of_eq ?_) (le_of_eq rfl)
  simp only [encST, encS, Nat.add_assoc]

theorem sweep_degree : pDegree [17,4,2,2,6,2,9,1,2,6] wE = 23 := by
  norm_num [wE, pDegree, mDegree]

end AdvancedEncryption.RingBTVW.LayerProgram.Encryption
