import PE.ExpLUT.Practical.CircuitFast.Butterfly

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
def runBits (k n d : ℕ) := depthBits k (twBits n d) (d+1)
def runCost (u k n d : ℕ) := depthGates u k (twBits n d) (d+1)

theorem runNet {x : S → RowData} {w : RowData}
    (hx : ∀ j<2^(d+1), CP G u k (fun t => x t j))
    (hw : ∀ j<2*n+2^(d+1), C (twBits n d) G (fun _ => w j)) (j : ℕ) :
    CP G (runCost u k n d) (runBits k n d) (fun t => FastTransform.run (d+1) n w (x t) j) := by
  apply spans (len:=2^(d+1)) (x:=fun t i => x t (rev (d+1) i)) (w:=tw n w)
  · intro i hi;exact hx _ (rev_lt hi)
  · intro a i hi
    apply hw
    have h := rootIndex n a i
    rw [Nat.mod_eq_of_lt hi] at h
    exact lt_of_le_of_lt h (Nat.lt_add_of_pos_right (by positivity))
  · simp

def fwBits (p : Params) (k d : ℕ) :=
  runBits (valWidth k+twBits p.n d+1) p.n d
def fwCost (p : Params) (k d : ℕ) :=
  runCost (fromMod k+0+timesC (valWidth k) (twBits p.n d))
    (valWidth k+twBits p.n d+1) p.n d

theorem embeddingNet (d : ℕ) {v : S → Fin p.n → ℝ}
    (w : ∀ i, RP G (fromMod k) (valWidth k) (fun t => v t i)) (j : Fin p.n) :
    CP G (fwCost p k d) (fwBits p k d) (fun t => embedding d (v t) j) := by
  have hx (i : Fin p.n) : CP G (fromMod k) (valWidth k) (fun t => (v t i : ℂ)) := by
    intro D e
    obtain ⟨_,l,z⟩ := w i D e
    exact ⟨_,l,z,rwZero⟩
  apply runNet (x:=fun t => twist (roots p.n d) (readRow (fun i => (v t i:ℂ))))
    (w:=roots p.n d)
  · intro i hi
    exact cTimes (rawAt (x:=fun t i => (v t i:ℂ)) hx i) (cv (rootWire (by omega)))
  · exact fun _ hi => rootWire hi

variable (L : Static P k) (d : ℕ)
include L
theorem blockNet (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T))
    (j : Fin p.n) (l : Fin p.tau) (a : Fin p.mBar) :
    CP G (fwCost p k d) (fwBits p k d) (fun t => slots d (A t).T j l a) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have q : p.q ≤ 2^k := h.qBits.trans (Nat.pow_le_pow_right (by decide) L.modulus)
  unfold slots
  apply embeddingNet
  intro i
  apply realIP (iLeft (centerI q (w a l i)) 64)
  intro t
  simp only [decode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity)];rfl

theorem whiteNet (x : SeedW P G X) (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (fwCost p k d) (fwBits p k d) (fun t => seedQ d P (X t) i j) := by
  unfold seedQ
  apply embeddingNet
  intro l
  apply realIP (extendI (iLeft (centerI L.seed (x (index i l))) 16)
    (by unfold valWidth; omega))
  intro t
  rw [L.grid]
  unfold decode
  push_cast
  ring



end
end ExpLUTSaved.KeyNet.Fast
