import PE.ExpLUT.Practical.Source.Roots

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

/-! Exact raw integers for the offline scalar operations. Each floor, signed
truncation and square root is certified by its two endpoint inequalities. -/
theorem trunc_pos (x : ℝ) (k : ℕ) (hl : (k:ℝ) ≤ x * 2^64)
    (hh : x * 2^64 < k+1) : quantize 64 x = k/2^64 := by
  unfold quantize trunc decode
  rw [ite_eq_left (le_trans (Nat.cast_nonneg k) hl),
    show ⌊x * 2 ^ 64⌋ = k from Int.floor_eq_iff.mpr (by push_cast; exact ⟨hl,hh⟩)]
  simp

theorem trunc_neg (x : ℝ) (k : ℕ) (hp : x * 2^64 < 0)
    (hl : (k:ℝ) ≤ -(x * 2^64)) (hh : -(x * 2^64) < k+1) :
    quantize 64 x = -(k:ℝ)/2^64 := by
  unfold quantize trunc decode
  rw [ite_eq_right hp.not_ge,
    show ⌊-(x * 2 ^ 64)⌋ = k from Int.floor_eq_iff.mpr (by push_cast; exact ⟨hl,hh⟩)]
  simp

theorem raw_root (a k : ℕ) (hl : k^2 ≤ a*2^64) (hh : a*2^64 < (k+1)^2) :
    root 64 (a/2^64) = k/2^64 := by
  rw [show (a:ℝ)/2^64 = decode 64 a by simp [decode], root_decode, sqrtRaw, isqrt_eq,
    ← (Nat.eq_sqrt'.mpr ⟨hl,hh⟩)]
  simp [decode]

theorem small_raw (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev) :
    base P = 48188407406131386946306592495070/2^64 ∧ bottomRoot P = 29814622688095735476870658/2^64 ∧
    SpectralSampler.cross P = -251309805964454865531/2^64 ∧ alpha P = 406183886399015174243705987/2^64 := by
  have s : SpectralSampler.square P p.sigma = 48188407406517995358129899518644/2^64 := by
    rw [SpectralSampler.square,hf,hs,trunc_pos _ 48188407406517995358129899518644] <;> try rw [trunc_pos _ 29814748342853529690065511]
    all_goals norm_num [small]
  have r : SpectralSampler.square P P.roundingStd = 386608411823307023574/2^64 := by
    rw [SpectralSampler.square,hf,hr,trunc_pos _ 386608411823307023574] <;> try rw [trunc_pos _ 84449194369442332672]
    all_goals norm_num [trapdoorStdDev]
  have g : SpectralSampler.square P P.gadgetStd = 406180462671861941642820648/2^64 := by
    rw [SpectralSampler.square,hf,hg,trunc_pos _ 406180462671861941642820648] <;> try rw [trunc_pos _ 86560424228678390988800]
    all_goals norm_num [trapdoorStdDev]
  have b : base P = 48188407406131386946306592495070/2^64 := by rw [base,s,r]; norm_num
  have d : bottom P = ((48188001225668715084364949674422:ℕ):ℝ)/2^64 := by rw [bottom,b,g]; norm_num
  have e : bottomRoot P = 29814622688095735476870658/2^64 := by
    rw [bottomRoot,hf,d,raw_root _ 29814622688095735476870658] <;> norm_num
  refine ⟨b,e,?_,?_⟩
  · rw [SpectralSampler.cross,hf,g,e,trunc_neg _ 251309805964454865531] <;> norm_num
  · unfold alpha
    dsimp only
    rw [hf,g,d,trunc_pos _ 3423727153232600885339] <;> try rw [trunc_pos _ 8943722946287432839975293293674338]
    all_goals norm_num

theorem calendar_raw (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev) :
    base P = 2974486898115447137877442168881328244/2^64 ∧ bottomRoot P = 7407401598430443778695741179/2^64 ∧
    SpectralSampler.cross P = -16160584286205549274/2^64 ∧ alpha P = 6489380329452399195274179763/2^64 := by
  have s : SpectralSampler.square P p.sigma = 2974486898115447524485853992188351818/2^64 := by
    rw [SpectralSampler.square,hf,hs,trunc_pos _ 2974486898115447524485853992188351818] <;> try rw [trunc_pos _ 7407401606510736398779222676]
    all_goals norm_num [calendar]
  have r : SpectralSampler.square P P.roundingStd = 386608411823307023574/2^64 := by
    rw [SpectralSampler.square,hf,hr,trunc_pos _ 386608411823307023574] <;> try rw [trunc_pos _ 84449194369442332672]
    all_goals norm_num [trapdoorStdDev]
  have g : SpectralSampler.square P P.gadgetStd = 6489380315294644123268413093/2^64 := by
    rw [SpectralSampler.square,hf,hg,trunc_pos _ 6489380315294644123268413093] <;> try rw [trunc_pos _ 345988349331605236957184]
    all_goals norm_num [trapdoorStdDev]
  have b : base P = 2974486898115447137877442168881328244/2^64 := by rw [base,s,r]; norm_num
  have d : bottom P = ((2974486891626066822582798045612915151:ℕ):ℝ)/2^64 := by rw [bottom,b,g]; norm_num
  have e : bottomRoot P = 7407401598430443778695741179/2^64 := by
    rw [bottomRoot,hf,d,raw_root _ 7407401598430443778695741179] <;> norm_num
  refine ⟨b,e,?_,?_⟩
  · rw [SpectralSampler.cross,hf,g,e,trunc_neg _ 16160584286205549274] <;> norm_num
  · unfold alpha
    dsimp only
    rw [hf,g,d,trunc_pos _ 14157755072005766670] <;> try rw [trunc_pos _ 2282899177668543565278528040988654276]
    all_goals norm_num

end
end AdvancedEncryption.ExpLUT.Practical.Source
