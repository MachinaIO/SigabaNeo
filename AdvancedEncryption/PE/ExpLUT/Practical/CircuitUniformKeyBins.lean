import PE.ExpLUT.Practical.CircuitUniformKeyFirst

/-! A 48-bin bounded scan for Extension.locate. All three loaded payloads
are fixed by the extension profile. The rank, offset, and accept words
come from the candidate tape. No validity assumption on the profile. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}
namespace Indexed
variable {x y w : S → Extension.Word}

def param : CDT.Params := ⟨0,0,FinitePE.factors⟩
theorem mass_eq (t : ℕ) : Extension.mass t = CDT.mass param t := by
  unfold Extension.mass CDT.mass
  by_cases h : t < 10*CDT.U
  · rw [ite_eq_right (show ¬ t ≥ 10*Extension.unit from not_le.mpr h),ite_eq_left h]; rfl
  rw [ite_eq_left (show t ≥ 10*Extension.unit from le_of_not_gt h),ite_eq_right h]
theorem env_lt (a : Extension.Profile) (i : ℕ) : a.env i < 2^64 := by
  rw [Extension.Profile.env,mass_eq]
  exact CDT.mass_lt _ _

def span (a : Extension.Profile) := 64+(48*a.step+1).size+a.cutoff.size
theorem base_lt (a : Extension.Profile) (i : ℕ) (hi : i < 48) : a.start i < 2^span a := by
  have b := Nat.mul_le_mul_right a.step (show i/2 ≤ 48 by omega)
  have l : 48*a.step+1 < 2^span a := Nat.size_le.mp (by unfold span; omega)
  unfold Extension.Profile.start
  omega
theorem wide (a : Extension.Profile) : 64 ≤ span a := by unfold span; omega

def load (d : Bits G 64 c) : Word G (fun t => (Extension.word (c t)).val) :=
  d.word.1.low 64

def triple (d : Bits G 192 c) :
    Word G (fun t => (Extension.words (c t)).1.val) ×'
    Word G (fun t => (Extension.words (c t)).2.1.val) ×'
    Word G (fun t => (Extension.words (c t)).2.2.val) := by
  have r := dropBits d (show 64+128 = 192 from rfl)
  exact ⟨load (takeBits d (by decide)),load (takeBits r (by decide)),load (dropBits r rfl)⟩

def threshold (b : Word G (fun t => (x t).val)) (j : ℕ) :
    Σ H, Plan G H (64*4) ×' Known H (fun t => decide ((x t).val < j)) := by
  by_cases s : j < 2^64
  · exact less b (wc j) (fun t => (x t).isLt) (fun _ => s)
  refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
  have l (t : S) := lt_of_lt_of_le (x t).isLt (le_of_not_gt s)
  simpa only [l,decide_true] using (kc (G := G) true)

def scan (r k : ℕ) := r*(64*4+k*3)
theorem locate_le (a : Extension.Profile) (x : Extension.Word) (r : ℕ) :
    Extension.locate a x r ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [Extension.locate]; split <;> omega

def scanNet (a : Extension.Profile) (b : Word G (fun t => (x t).val))
    (payload : ℕ → ℕ) (l : ∀ i, i < 48 → payload i < 2^k) (r : ℕ) (hr : r < 48) :
    Σ H, Plan G H (scan r k) ×'
      Word H (fun t => payload (Extension.locate a (x t) r)) := by
  induction r with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc (payload 0)⟩
  | succ r ih =>
    obtain ⟨_,e,z⟩ := ih (by omega)
    obtain ⟨_,s,y⟩ := threshold (x := x) (b.up e) (a.cut (r+1))
    have h : Net.Fits (fun t => payload (Extension.locate a (x t) r)) k := fun t =>
      l _ ((locate_le _ _ _).trans_lt (by omega))
    obtain ⟨_,v,w⟩ := mux y (z.up s) (wc (payload (r+1))) h (fun _ => l _ hr)
    refine ⟨_,((e.seq s).seq v).weaken (by unfold scan; rw [Nat.succ_mul r]; omega),?_⟩
    convert w using 1
    funext t
    simp only [Extension.locate,apply_ite payload,decide_eq_true_eq]

def offsetNet (a : Extension.Profile) (b : Word G (fun t => (x t).val)) :
    Σ H, Plan G H (64*modStep 64) ×' Word H (fun t => (x t).val % a.step) := by
  by_cases l : a.step = 0
  · exact ⟨_,Plan.nil.weaken (Nat.zero_le _),by simpa only [l,Nat.mod_zero]⟩
  by_cases w : a.step ≤ 2^64
  · exact RingNet.reduce _ (Nat.pos_of_ne_zero l) w b (fun t => (x t).isLt)
  refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
  have s (t : S) : (x t).val < a.step := (x t).isLt.trans (lt_of_not_ge w)
  simpa only [Nat.mod_eq_of_lt (s _)]

end Indexed
end
end ExpLUTSaved.Uniform.KeyNet
