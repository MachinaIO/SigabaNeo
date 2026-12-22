import PE.ExpLUT.Practical.CircuitUniformKeyGPV

/-! Physical block addressing and guarded row collection for Draw.rows.
The original enumeration is preserved, including the sum-type coordinates. -/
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

variable {ι : Type} [Fintype ι] {U : Ctx S → (S → α) → Type}
  {R' : Ctx S → (S → β) → Type} {a : S → Option α}

def RowW (ι : Type) (W : Ctx S → (S → α) → Type)
    (G : Ctx S) (x : S → ι → α) := ∀ i, W G (fun t => x t i)
omit [Fintype ι] in
def srow (e : Stable U) : Stable (RowW ι U) := fun _ _ d _ y i => e d (y i)

@[macro_inline] def mapBuild (h : Build G u U a) {g : S → α → β}
    (run : ∀ D, G ≼ₛ D → ∀ y, U D y → Σ H, Plan D H v ×' R' H (fun t => g t (y t))) :
    Build G (u+v) R' (fun t => (a t).map (g t)) := by
  obtain ⟨D,p,b,x,w,l⟩ := h
  obtain ⟨_,s,z⟩ := run D p.sub x w
  refine ⟨_,p.seq s,?_,_,z,?_⟩
  · simpa only [Option.isSome_map] using b.up s
  intro t h1
  simp only [Option.isSome_map] at h1
  dsimp only; rw [l _ h1]; rfl

@[macro_inline] def byRows {x : S → ι → Option α} (st : Stable U)
    (order : ι ≃ Fin (Fintype.card ι))
    (run : ∀ i, ∀ D, G ≼ₛ D → Build D u U (fun t => x t i)) :
    Build G (rows (Fintype.card ι) u) (RowW ι U) (fun t => BlockSampler.gather (x t)) := by
  have e (t : S) : BlockSampler.gather (x t) =
      (BlockSampler.gather (fun j => x t (order.symm j))).map (fun a i => a (order i)) := by
    by_cases h : ∀ i, (x t i).isSome
    · have g : ∀ j, (x t (order.symm j)).isSome := fun j => h _
      simp only [BlockSampler.gather,dite_eq_left h,dite_eq_left g,Option.map_some]
      congr 1
      funext i
      simp
    have g : ¬∀ j, (x t (order.symm j)).isSome := by
      intro h1
      exact h fun i => by simpa only [Equiv.symm_apply_apply] using h1 (order i)
    simp only [BlockSampler.gather,dite_eq_right h,dite_eq_right g,Option.map_none]
  simp only [e]
  exact mapBuild (v := 0) (collect (a := fun t j => x t (order.symm j)) st (fun i => run _))
    (fun _ _ _ w => ⟨_,.nil,fun i => w (order i)⟩)

def blockBits (d : Bits G (m*n) c) (i : Fin m) :
    Bits G n (fun t => List.ofFn (BitString.block (BitString.ofList (m*n) (c t)) i)) := by
  refine ⟨by simp,?_⟩
  intro j hj
  let l := finProdFinEquiv (i,⟨j,hj⟩)
  simp only [List.getElem?_ofFn,dite_eq_left hj,Option.getD_some,BitString.block,BitString.ofList,
    List.getD_eq_getElem?_getD]
  exact d.2 l l.isLt

@[macro_inline] def drawRows [DecidableEq ι] (st : Stable U) (order : ι ≃ Fin (Fintype.card ι))
    {x : S → ι → List Bool → Option α} (d : Bits G (Fintype.card ι*n) c)
    (run : ∀ i, ∀ D, G ≼ₛ D → ∀ b, Bits D n b → Build D u U (fun t => x t i (b t))) :
    Build G (rows (Fintype.card ι) u) (RowW ι U)
      (fun t => (FiniteSampler.Draw.rows order n (x t)).read (c t)) := by
  apply byRows st order
  intro i D e
  exact run i D e _ (blockBits (d.up e) (order i))

@[macro_inline] def drawFin {x : S → Fin m → List Bool → Option α} (st : Stable U)
    (d : Bits G (m*n) c)
    (run : ∀ i, ∀ D, G ≼ₛ D → ∀ b, Bits D n b → Build D u U (fun t => x t i (b t))) :
    Build G (rows m u) (Vec m U)
      (fun t => (FiniteSampler.Draw.rows (finCongr (Fintype.card_fin m).symm) n
        (x t)).read (c t)) := by
  have l := drawRows st (finCongr (Fintype.card_fin m).symm)
    (x := x) (c := c) (n := n)
    (by simpa only [Fintype.card_fin] using d) run
  exact padBuild l (by rw [Fintype.card_fin])

def tapeBits {G : Ctx (Frame m n)} (e : initial m n ≼ₛ G) :
    Bits G m (fun t : Frame m n => t.1.val) :=
  coins.trans e

end
end ExpLUTSaved.Uniform.KeyNet
