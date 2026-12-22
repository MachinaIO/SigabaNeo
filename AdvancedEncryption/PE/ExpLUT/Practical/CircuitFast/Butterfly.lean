import PE.ExpLUT.Practical.CircuitFast.Decode

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}

open FastTransform

/-- All constant twiddles used by twist, butterflies and finish.
The extra summand also covers lengths unrelated to the transform depth. -/
def twBits (n d : ℕ) :=
  (Finset.range (2*n+2^(d+1))).sup fun i => height (roots n d i)

theorem rootWire {i : ℕ} (hi : i<2*n+2^(d+1)) :
    C (twBits n d) G (fun _ => roots n d i) := by
  have h : height (roots n d i) ≤ twBits n d :=
    Finset.le_sup (f:=fun j => height (roots n d j)) (Finset.mem_range.mpr hi)
  have he := raw_roots n d i
  refine ⟨rStatic ?_ (max_le_iff.mp h).1,rStatic ?_ (max_le_iff.mp h).2⟩
  · exact ⟨(rawRoots n d i).re,congrArg Complex.re he⟩
  · exact ⟨(rawRoots n d i).im,congrArg Complex.im he⟩

theorem rootIndex (n k j : ℕ) : j%2^k*(2*n/2^(k+1)) ≤ 2*n := by
  have h := Nat.mod_lt j (by positivity : 0<2^k)
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (h.le.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.le_succ k)))).trans (Nat.div_mul_le_self _ _)

def depthBits (k r : ℕ) : ℕ → ℕ
  | 0 => k
  | m+1 => max (depthBits k r m) (depthBits k r m+r+1)+1

def depthGates (u k r : ℕ) : ℕ → ℕ
  | 0 => u
  | m+1 =>
    let a := depthBits k r m
    let cost := depthGates u k r m
    cost+(cost+0+timesC a r)+addC a (a+r+1)

/-- One output after m radix-two spans. Each complex product truncates
its four Q64 products before the signed butterfly addition. -/
theorem spans {x : S → ℕ → ℂ} {w : FastTransform.Twiddle} {b len : ℕ}
    (hx : ∀ j<len, CP G u k (fun t => x t j))
    (hw : ∀ a i, i<2^a → C r G (fun _ => w a i))
    (hb : b+2^m≤len) (j : ℕ) :
    CP G (depthGates u k r m) (depthBits k r m)
      (fun t => stages w (x t) m b j) := by
  induction m generalizing b j with
  | zero => exact hx b (by simp only [pow_zero] at hb;omega)
  | succ m ih =>
    rw [pow_succ] at hb
    have l := ih (b:=b) (by omega) (j%2^m)
    have z := ih (b:=b+2^m) (by omega) (j%2^m)
    have y := cTimes z (cv (hw m _ (Nat.mod_lt j (by positivity))))
    simp only [stages,FastTransform.select]
    by_cases h : j<2^m
    · simp only [ite_eq_left h];exact cAdd l y
    · simp only [ite_eq_right h];exact cSub l y

theorem rawAt {x : S → Fin n → ℂ} (hx : ∀ i, CP G u k (fun t => x t i))
    (i : ℕ) : CP G u k (fun t => readRow (x t) i) := by
  by_cases hi : i<n
  · simp only [readRow,dite_eq_left hi];exact hx _
  · simp only [readRow,dite_eq_right hi];exact (cv cZero).pad (Nat.zero_le _)

end
end ExpLUTSaved.KeyNet.Fast
