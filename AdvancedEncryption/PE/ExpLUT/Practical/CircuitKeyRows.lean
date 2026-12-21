import PE.ExpLUT.Practical.CircuitKeyGPV

/-! Physical block addressing and guarded row collection for Draw.rows.
The original enumeration is preserved, including the sum-type coordinates. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable {ι : Type} [Fintype ι] {U : Ctx S → (S → α) → Prop}
  {R' : Ctx S → (S → β) → Prop} {a : S → Option α}

def RowW (ι : Type) (W : Ctx S → (S → α) → Prop)
    (G : Ctx S) (x : S → ι → α) := ∀ i, W G (fun t => x t i)
omit [Fintype ι] in
theorem srow (e : Stable U) : Stable (RowW ι U) := fun _ _ d _ y i => e d (y i)

theorem mapBuild (h : Build G u U a) {g : S → α → β}
    (run : ∀ D, G ⊆ D → ∀ y, U D y → ∃ H, Plan D H v ∧ R' H (fun t => g t (y t))) :
    Build G (u+v) R' (fun t => (a t).map (g t)) := by
  obtain ⟨D,p,b,x,w,l⟩ := h
  obtain ⟨_,s,z⟩ := run D p.sub x w
  refine ⟨_,p.seq s,?_,_,z,?_⟩
  · simpa only [Option.isSome_map] using b.up s
  intro t h1
  simp only [Option.isSome_map] at h1
  dsimp only; rw [l _ h1]; rfl

theorem byRows {x : S → ι → Option α} (st : Stable U)
    (order : ι ≃ Fin (Fintype.card ι))
    (run : ∀ i, ∀ D, G ⊆ D → Build D u U (fun t => x t i)) :
    Build G (rows (Fintype.card ι) u) (RowW ι U) (fun t => BlockSampler.gather (x t)) := by
  let v := fun t j => x t (order.symm j)
  have e (t : S) : BlockSampler.gather (x t) =
      (BlockSampler.gather (v t)).map (fun a i => a (order i)) := by
    by_cases h : ∀ i, (x t i).isSome
    · have g : ∀ j, (v t j).isSome := fun j => h _
      simp only [BlockSampler.gather,dite_eq_left h,dite_eq_left g,Option.map_some]
      congr 1
      funext i
      simp [v]
    have g : ¬∀ j, (v t j).isSome := by
      intro h1
      exact h fun i => by simpa only [v,Equiv.symm_apply_apply] using h1 (order i)
    simp only [BlockSampler.gather,dite_eq_right h,dite_eq_right g,Option.map_none]
  simp only [e]
  exact mapBuild (v := 0) (collect (a := v) st (fun i => run _))
    (fun _ _ _ w => ⟨_,.nil,fun i => w (order i)⟩)

theorem blockBits (d : Bits G (m*n) c) (i : Fin m) :
    Bits G n (fun t => List.ofFn (BitString.block (BitString.ofList (m*n) (c t)) i)) := by
  refine ⟨by simp,?_⟩
  intro j hj
  let l := finProdFinEquiv (i,⟨j,hj⟩)
  simp only [List.getElem?_ofFn,dite_eq_left hj,Option.getD_some,BitString.block,BitString.ofList,
    List.getD_eq_getElem?_getD]
  exact d.2 l l.isLt

theorem drawRows [DecidableEq ι] (st : Stable U) (order : ι ≃ Fin (Fintype.card ι))
    {x : S → ι → List Bool → Option α} (d : Bits G (Fintype.card ι*n) c)
    (run : ∀ i, ∀ D, G ⊆ D → ∀ b, Bits D n b → Build D u U (fun t => x t i (b t))) :
    Build G (rows (Fintype.card ι) u) (RowW ι U)
      (fun t => (FiniteSampler.Draw.rows order n (x t)).read (c t)) := by
  apply byRows st order
  intro i D e
  exact run i D e _ (blockBits (d.up e) (order i))

theorem drawFin {x : S → Fin m → List Bool → Option α} (st : Stable U)
    (d : Bits G (m*n) c)
    (run : ∀ i, ∀ D, G ⊆ D → ∀ b, Bits D n b → Build D u U (fun t => x t i (b t))) :
    Build G (rows m u) (Vec m U)
      (fun t => (FiniteSampler.Draw.rows (finCongr (Fintype.card_fin m).symm) n
        (x t)).read (c t)) := by
  have l := drawRows st (finCongr (Fintype.card_fin m).symm)
    (x := x) (c := c) (n := n)
    (by simpa only [Fintype.card_fin] using d) run
  exact padBuild l (by rw [Fintype.card_fin])

theorem tapeBits {G : Ctx (Frame m n)} (e : initial m n ⊆ G) :
    Bits G m (fun t : Frame m n => t.1.val) :=
  ⟨fun t => t.1.property,fun i hi => Or.inl (e (Or.inl ⟨_,⟨i,hi,rfl⟩,rfl⟩))⟩

end
end ExpLUTSaved.KeyNet
