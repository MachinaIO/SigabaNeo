import PE.RingBTVW.LayerRowIdealSetup
import PE.RingBTVW.LayerSamplingCost
import PE.RingBTVW.Prog.Decode

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Cslib Cslib.Probability

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ)
local notation "ringS" => (paramsAt (N := N) n hk)
local notation "cols" => Fin c.d
local notation "I" => (Input n × Fin 2 × Fresh.Col k × Fin k × Fin N)
local notation "J" => (I × Fresh.Col k)

abbrev columnsCodec := FixedEnc.fun (α := J) (FixedEnc.fun (α := cols) bitEnc)

def tailCodec := (columnsCodec (N := N) c n).prod
  ((Encryption.randomMatrixCodec c n).prod (Encryption.errorCodec (N := N) hk n))
def coinsCodec := (ringEnc N K).prod (tailCodec hk c n)

abbrev CoinFields := Rg N K × (J → cols → Bool) ×
  (Input n → Matrix cols (Fresh.Col k) (Rg N K)) × (I → Matrix (Fin 1) (Fresh.Col k) (Rg N K))

noncomputable def coins := (PMF.uniformOfFintype (Rg N K)).bind fun u =>
  (Cslib.Probability.PMF.pi fun _ : J => PMF.uniformOfFintype (cols → Bool)).bind fun w =>
  (lawRmBin (S := ringS) (Wd := cols)).bind fun rm =>
  (Encryption.flood hk c n).map fun e => (u,w,rm,e)

private abbrev binaryCount := (Enum.list (α := Input n × Fresh.Col k)).length * (List.finRange c.d).length
private abbrev errorCount := (Enum.list (α := J × Fin N)).length

/-- Append four independent fields in the order consumed by the deterministic
hybrid-five evaluator, with column-major binary matrices. -/
def sample : XProg 7 :=
  (coinsF (N*K)).seq ((coinsF (fixLen (columnsCodec (N := N) c n))).seq
    ((repF (binaryCount c n) (entB N K)).seq (repF (errorCount (N := N) (k := k) n) (entF K c.w))))

def sampleBound : Bnd :=
  (bCoins (N*K)).seq ((bCoins (fixLen (columnsCodec (N := N) c n))).seq
    (((bEntB N K).count (binaryCount c n)).seq ((bEntF K c.w).count (errorCount (N := N) (k := k) n))))

theorem sample_resources : ATBb (sample c n) (sampleBound c n) :=
  (atbb_coinsF _).seq ((atbb_coinsF _).seq
    ((atbb_repF (atbb_entB N K) (preserves6_entB N K) _).seq (atbb_repF (atbb_entF K c.w) (preserves6_entF K c.w) _)))

theorem sample_wf : (sample c n).WF :=
  ⟨wf_coinsF _,wf_coinsF _,wf_repF (body := entB N K) ⟨wf_coinAp _ _,wf_zerosF _⟩
    ⟨preserves_coinAp (by decide) (by decide),preserves_zerosF _ (by decide)⟩ _,
    wf_repF (body := entF K c.w) ⟨wf_coinsF _,wf_zerosF _⟩
      ⟨preserves_coinsF _ (by decide),preserves_zerosF _ (by decide)⟩ _⟩

theorem sample_law [NeZero c.d] (hN : 0 < N) (hK : 0 < K) :
    AppendLaw (sample c n) 0 P5 ((coins hk c n).map (coinsCodec hk c n).enc) := by
  have hw : (Cslib.Probability.PMF.pi fun _ : J => PMF.uniformOfFintype (cols → Bool)).map
      (columnsCodec (N := N) c n).enc = BitString.uniformList (fixLen (columnsCodec (N := N) c n)) := by
    rw [columnsCodec,fun_enc_pi,unif_fun bitEnc unif_bits,catPow_uniformList]
    rfl
  have law := AppendLaw.seq (law_coinsF5 (N*K)) (AppendLaw.seq (law_coinsF5 (fixLen (columnsCodec (N := N) c n)))
    (AppendLaw.seq (law_repF (law_entB (N := N) (K := K)) (binaryCount c n))
      (law_repF (law_entF (K := K) c.w) (errorCount (N := N) (k := k) n)) P5_upd0) P5_upd0) P5_upd0
  rw [←unif_ring N K,←hw,←Encryption.rmLaw_eq (n := n) hk c hN hK,←Encryption.eLaw_eq (n := n) hk c] at law
  convert law using 1 <;> try rfl
  unfold coins
  simp only [cat,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rfl

/-- Tape zero contains the tagged sample followed by the four random fields. Tape
one still holds the attribute, and every scratch tape is empty. -/
theorem draw_law [NeZero c.d] (hN : 0 < N) (hK : 0 < K) (rows attr : List Bool) :
    (liftP (by decide : 5 ≤ 632) (sample c n)).law (io2 (R := 632) rows attr []) =
      (coins hk c n).map fun r => io2 (R := 632) (rows ++ (coinsCodec hk c n).enc r) attr [] := by
  let l := ioS (R := 5) rows attr []
  have small := sample_law hk c n hN hK l (show P5 l from ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩)
  change (liftP _ _).law (ioS rows attr []) = _
  rw [law_liftP,small,PMF.map_comp,PMF.map_comp]
  congr 1
  funext r
  have eq : Function.update l 0 (l 0 ++ (coinsCodec hk c n).enc r) =
      ioS (R := 5) (rows ++ (coinsCodec hk c n).enc r) attr [] := by
    funext i
    by_cases h : i = 0
    · subst i; rw [Function.update_self]; rfl
    · have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
      simp [l,ioS,h,hv]
  exact (congrArg _ eq).trans (embedF_ioS _ rows attr _ attr [])

section

variable (S t : ℕ)
local notation "a" => (t+1)
local notation "m" => (parameterIndex S (t+1))
local notation "par" => (config m (predicateBound S (t+1)))
local notation "hbits" => (digit_capacity m)

/-- A literal counter stores the binary expansion of its count in the program. -/
theorem counter_size {k d : ℕ} (i j : Fin k) {f : ℕ → ℕ} (h : PolyCost f d) :
    PolyCost (fun t => (natP i j (f t)).size) 1 := by
  apply (((PolyCost.const 195).mul h.bitLength).add (PolyCost.const 36)).mono
  exact fun t => size_natP_le i j _ _ (Nat.lt_size_self _)

/-- The binary counters for the four independent fields grow at most linearly in
the layer parameter, including the two compiled repeated-entry bodies. -/
theorem sample_size : PolyCost (fun t => (sample (config (parameterIndex S (t+1))
    (predicateBound S (t+1))) (t+1)).size) 1 := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 := (columns_upper S).succIndex
  have self : PolyCost (fun t : ℕ => t) 1 := PolyCost.index
  have minWidth : PolyCost (fun t => min (config (parameterIndex S (t+1)) (predicateBound S (t+1))).w
      (modulusBits (parameterIndex S (t+1)))) 2 := hk.mono fun _ => Nat.min_le_right ..
  simp only [sample,entB,entF,zerosF,coinsF,repF,forN,withCount,size_seq,size_loop]
  simp only [binaryCount,errorCount,fixLen,Enum.length_prod,Algo.len_fin,
    List.length_finRange]
  apply PolyCost.weaken
  · with_reducible
      repeat' first | exact minWidth | exact hn | exact hk | exact hd | exact hc | exact self
                    | exact PolyCost.const _ | apply counter_size | apply PolyCost.add
                    | apply PolyCost.mul | apply PolyCost.sub
  · decide

theorem sample_polynomial : PolynomialSampler (fun t => sampleBound
    (config (parameterIndex S (t+1)) (predicateBound S (t+1))) (t+1)) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 := (columns_upper S).succIndex
  have self : PolyCost (fun t : ℕ => t) 1 := PolyCost.index
  have minWidth : PolyCost (fun t => min (config (parameterIndex S (t+1)) (predicateBound S (t+1))).w
      (modulusBits (parameterIndex S (t+1)))) 2 := hk.mono fun _ => Nat.min_le_right ..
  simp only [sampleBound,bCoins,bEntB,bEntF,bZeros,binaryCount,errorCount,fixLen,Enum.length_prod,
    Algo.len_fin,List.length_finRange]
  with_reducible
    repeat' first | apply PolynomialSampler.seq | apply PolynomialSampler.count
                  | exact PolynomialSampler.coins | exact PolynomialSampler.zeros
                  | exact minWidth | exact hn | exact hk | exact hd | exact hc | exact self
                  | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add | apply PolyCost.sub

private noncomputable abbrev split (z : Rows S a .realFive × Rows S a .realFive) :=
  let f := enumFin (Idx5 (Fin (columns m)) (digits m))
  split5 (z.1 ∘ f,z.2 ∘ f)

private noncomputable abbrev rowCodec := inst5Enc (N := degree m) (K := modulusBits m)
  (k := digits m) (columns m)

/-- The parser already supplies the first row with the normal-form sign convention. -/
theorem row_layout (z : Rows S a .realFive × Rows S a .realFive) :
    rowWord S a .realFive z = true :: (rowCodec S t).enc (split S t z) := by
  let f := enumFin (Idx5 (Fin (columns m)) (digits m))
  let enc := (ringEnc (degree m) (modulusBits m)).enc
  rw [rowCodec,split,inst5Enc_split5]
  change true :: _ = true :: ((Enum.list.flatMap fun i => enc (-z.1 (f i))) ++
      Enum.list.flatMap fun i => enc (z.2 (f i)))
  rw [flatMap_enumFin (α := Idx5 (Fin (columns m)) (digits m)) (fun i => enc (-z.1 i)),flatMap_enumFin (α := Idx5 (Fin (columns m)) (digits m)) (fun i => enc (z.2 i))]
  rfl

/-- Factoring selection through the compiled coin sampler leaves only deterministic
arithmetic on the decoded rows and the four sampled fields. -/
theorem selects_of_evaluator (eval : XProg 634)
    (he : ∀ inst (x : Growing.Attribute a) r, r ∈ (coins hbits par a).support →
      eval.law (io2 (R := 632) ((true :: (rowCodec S t).enc inst) ++ (coinsCodec hbits par a).enc r)
        (Growing.encAttribute a x) []) =
      PMF.pure (io2 (R := 632) ((selectedCodec S t).enc
        (fiveOutput S t inst x r.1 r.2.1 r.2.2.1 r.2.2.2)) [] [])) :
    SelectsRows S t .realFive ((liftP (by decide : 5 ≤ 632) (sample par a)).seq eval) := by
  intro z x
  have : NeZero (Conf.d par) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  rw [XProg.law_seq,draw_law hbits par a (Nat.two_pow_pos _) (Nat.two_pow_pos _),PMF.bind_map]
  let output := Function.uncurry (fun u => Function.uncurry (fun w => Function.uncurry (fiveOutput S t (split S t z) x u w)))
  have joint : selectRows S t .realFive z x = (coins hbits par a).map output := by
    unfold selectRows selectFive coins
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.map_bind,PMF.map_comp,bind_pure_eq_map]
    rfl
  rw [joint,PMF.map_comp,← PMF.bind_pure_comp]
  rw [row_layout S t z]
  exact PMF.bind_congr_on_support _ _ _ (fun r hr => he (split S t z) x r hr)

end

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
