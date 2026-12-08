import PE.RingBTVW.LayerRowThreeSelection
import PE.RingBTVW.LayerRowFiveSelection

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (c : Conf N K k)
local notation "Coeff" => Rg N K
local notation "wide" => Matrix (Fin 1) (Fin c.d) Coeff
local notation "small" => Matrix (Fin 1) (Fresh.Col k) Coeff
local notation "D" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "C" => matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k)
local notation "E" => ringEnc N K

abbrev Fields := wide × Coeff × Coeff × wide × small × small × Coeff

def fieldCodec := (D).prod ((E).prod ((E).prod ((D).prod ((C).prod ((C).prod E)))))

noncomputable def fields : PMF (Fields c) :=
  (PMF.uniformOfFintype wide).bind fun B => (PMF.uniformOfFintype Coeff).bind fun p =>
    (χR c).bind fun σ => (rowLaw (χR c) (Fin c.d)).bind fun e₀ =>
    (rowLaw (χR c) (Fresh.Col k)).bind fun ea => (rowLaw (χR c) (Fresh.Col k)).bind fun ez =>
    (χR c).map fun ep => (B,p,σ,e₀,ea,ez,ep)

private abbrev count (ι : Type) [Enum ι] := (Enum.list (α := ι)).length * N

/-- Append the two public fields, normal-form secret, and four independent errors. -/
def sample (X : ChiSampler c) : XProg 7 :=
  (coinsF (fixLen D)).seq <| (coinsF (N*K)).seq <| (repF N X.P).seq <|
    (repF (count (N := N) (Fin c.d)) X.P).seq <| (repF (count (N := N) (Fresh.Col k)) X.P).seq <|
    (repF (count (N := N) (Fresh.Col k)) X.P).seq (repF N X.P)

def sampleBound (X : ChiSampler c) : Bnd :=
  (bCoins (fixLen D)).seq <| (bCoins (N*K)).seq <| (X.B.count N).seq <|
    (X.B.count (count (N := N) (Fin c.d))).seq <| (X.B.count (count (N := N) (Fresh.Col k))).seq <|
    (X.B.count (count (N := N) (Fresh.Col k))).seq (X.B.count N)

theorem sample_resources (X : ChiSampler c) : ATBb (sample c X) (sampleBound c X) :=
  (atbb_coinsF _).seq <| (atbb_coinsF _).seq <| (atbb_repF X.atb X.pres6 _).seq <|
    (atbb_repF X.atb X.pres6 _).seq <| (atbb_repF X.atb X.pres6 _).seq <|
    (atbb_repF X.atb X.pres6 _).seq (atbb_repF X.atb X.pres6 _)

/-- The seven-field sampler uses polynomially many states including the family
noise sampler in each of its five counted loops. -/
theorem sample_size (S : ℕ) : PolyCost (fun t =>
    let m := parameterIndex S (t+1)
    (sample (config m (predicateBound S (t+1))) (sampler m (predicateBound S (t+1)))).size) 2 := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 := (columns_upper S).succIndex
  have noise := (sampler_program_degree S).succIndex
  simp only [sample,coinsF,repF,forN,withCount,size_seq,size_loop,count,fixLen,Algo.len_col,Algo.len_fin]
  apply PolyCost.weaken
  · with_reducible
      repeat' first | exact noise | exact hn | exact hk | exact hd | exact hc | exact PolyCost.const _
                    | apply Five.counter_size | apply PolyCost.add | apply PolyCost.mul
  · decide

theorem sample_polynomial (S : ℕ) : PolynomialSampler (fun t =>
    let m := parameterIndex S (t+1)
    sampleBound (config m (predicateBound S (t+1))) (sampler m (predicateBound S (t+1)))) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 := (columns_upper S).succIndex
  simp only [sampleBound,bCoins,count,fixLen,Algo.len_fin,Algo.len_col]
  with_reducible
    repeat' first | exact PolynomialSampler.noise S | exact PolynomialSampler.coins
                  | apply PolynomialSampler.seq | apply PolynomialSampler.count
                  | exact hn | exact hk | exact hd | exact hc | exact PolyCost.const _ | apply PolyCost.mul

theorem sample_wf (X : ChiSampler c) : (sample c X).WF :=
  ⟨wf_coinsF _,wf_coinsF _,wf_repF X.wf X.pres6 _,wf_repF X.wf X.pres6 _,
    wf_repF X.wf X.pres6 _,wf_repF X.wf X.pres6 _,wf_repF X.wf X.pres6 _⟩

theorem sample_law (X : ChiSampler c) :
    AppendLaw (sample c X) 0 P5 ((fields c).map (fieldCodec c).enc) := by
  have noise (ι : Type) [Fintype ι] [DecidableEq ι] [Enum ι] :
      catPow (μχ c) (count (N := N) ι) = (rowLaw (χR c) ι).map
        (matEnc (N := N) (K := K) (Fin 1) ι).enc := by
    rw [rowLaw_enc,χR_enc,catPow_mul]
  have law := AppendLaw.seq (law_coinsF5 (fixLen D)) (AppendLaw.seq (law_coinsF5 (N*K))
    (AppendLaw.seq (law_repF X.law N) (AppendLaw.seq (law_repF X.law (count (N := N) (Fin c.d)))
    (AppendLaw.seq (law_repF X.law (count (N := N) (Fresh.Col k))) (AppendLaw.seq
    (law_repF X.law (count (N := N) (Fresh.Col k))) (law_repF X.law N) P5_upd0) P5_upd0)
    P5_upd0) P5_upd0) P5_upd0) P5_upd0
  have pub : BitString.uniformList (fixLen D) = (PMF.uniformOfFintype wide).map (D).enc :=
    (unif_row (Fin c.d)).symm
  rw [pub,← unif_ring N K,← χR_enc c,noise (Fin c.d),noise (Fresh.Col k)] at law
  convert law using 1 <;> try rfl
  unfold fields
  simp only [cat,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rfl

variable (S t : ℕ)
local notation "n" => t+1
local notation "m" => parameterIndex S (t+1)
local notation "par" => config m (predicateBound S (t+1))
local notation "ringS" => ringAt m (t+1)
local notation "k₀" => digits m
local notation "kRow" => Matrix (Fin 1) (Fresh.Col k₀) (Rg (degree m) (modulusBits m))
local notation "ρ" => Pub (Fin (Conf.d par)) (Rg (degree m) (modulusBits m)) k₀

/-- Convert the standard sample and seven independent fields into a normal-form pair. -/
noncomputable def virtualRows (ab : kRow × kRow) (r : Fields par) : ρ × ρ :=
  let (B,p,σ,e₀,ea,ez,ep) := r
  let z := (ringS).Γ₁.G - ab.2
  ((B,ab.1,z,p),(-(Fresh.scalar σ*B)+e₀,-(Fresh.scalar σ*ab.1)+ea,
    -(Fresh.scalar σ*z)+ez,-(σ*p)+ep))

theorem virtualRows_law (ab : kRow × kRow) :
    (fields par).map (virtualRows S t ab) = normalRows S t ab := by
  unfold normalRows fields
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind,PMF.map_comp,bind_pure_eq_map]
  rfl

private noncomputable abbrev split (v : Rows S n .realThree × Rows S n .realThree) :=
  let e := enumFin (Fresh.Col k₀)
  split3 (v.1 ∘ e,v.2 ∘ e)

theorem row_layout (v : Rows S n .realThree × Rows S n .realThree) :
    rowWord S n .realThree v = true :: (inst3Enc (N := degree m) (K := modulusBits m)
      (k := k₀)).enc (split S t v) := by
  let enc := (ringEnc (degree m) (modulusBits m)).enc
  let e := enumFin (Fresh.Col k₀)
  rw [split,inst3Enc_split3]
  change true :: _ = true :: ((Enum.list.flatMap fun j => enc (v.1 (e j))) ++
    Enum.list.flatMap fun j => enc (v.2 (e j)))
  rw [flatMap_enumFin (α := Fresh.Col k₀) (fun i => (ringEnc _ _).enc (v.1 i)),
    flatMap_enumFin (α := Fresh.Col k₀) (fun i => (ringEnc _ _).enc (v.2 i))]
  rfl

/-- A normal-form row generator followed by the compiled fifth selector realizes
the real third challenger, including the private witness for later queries. -/
theorem selects_of_normalRows (prep : XProg 634)
    (law : ∀ (ab : kRow × kRow) (x : Growing.Attribute n),
      prep.law (io2 (R := 632) (true :: (inst3Enc (N := degree m) (K := modulusBits m)
        (k := k₀)).enc ab) (Growing.encAttribute n x) []) =
      (normalRows S t ab).map fun i => io2 (R := 632) (true :: (inst5Enc (N := degree m)
        (K := modulusBits m) (k := k₀) (Conf.d par)).enc i) (Growing.encAttribute n x) []) :
    SelectsRows S t .realThree (prep.seq (Five.selection S t)) := by
  intro v x
  rw [row_layout S t v,law_seq,law,PMF.bind_map]
  change _ = ((selectThree S t (split S t v) x).map _)
  rw [selectThree_normalRows,PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun i => Five.selection_on_instance S t i x)

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three
