import PE.ExpLUT.Practical.CircuitKeyIndexed

/-! Split the actual machine PMF into the indexed extension and the
independent anchor laws conditional on each extension. This retains the
target-dependent change in the successful column distribution. -/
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
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) {A : S → Input p}
open DecNet
open SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}
namespace Indexed
variable {x y w : S → Extension.Word}

open BlockSampler

theorem splitLaw [Fintype α] (a : Extension.Profile) (enc : ℤ → α)
    (n g r : ℕ) (post : (Fin n → α) → List Bool → Option β) :
    (BitString.uniformList (Extension.tapeBits n g r)).map (Extension.readKey a enc n g r post) =
      proceed (Extension.extension a enc n (r+1)) fun v =>
        (BitString.uniformList g).map (post v) := by
  let f := fun t : Option (Fin n → α) × List Bool => t.1.bind (post · t.2)
  change PMF.map (f ∘ Extension.indexed a enc n g r) _ = _
  rw [← PMF.map_comp, Extension.indexed_law.2.1, Extension.separate, PMF.map_bind,proceed]
  apply congrArg (PMF.bind _)
  funext v
  rw [PMF.map_comp]
  cases v with
  | none => exact PMF.map_const _ _
  | some v => rfl

theorem indexedLaw {C : Circuit (Extension.indexedCore h P (generated P f z) a r).keyGen}
    (ok : Size h (Extension.allocated p r) (work p k a r) (run h z a r) C)
    (F : BP p) (K : PK p) (T : Trap p) :
    let _ : NeZero p.q := ⟨h.hq.ne'⟩
    (program C).compile.run ((input h).code.enc ((K,T),F)) =
      (proceed (Extension.extension a (Extension.encode p) (Extension.slots p) (r+1)) fun u =>
        let v := Extension.inflate p u
        (independent fun i => output (target K T F v i) P (generated P f z)).map
          (fun y => y.bind (checkedKey v))).map (keyCode h).put := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  refine (onInput ok F K T).1.trans (congrArg (PMF.map (keyCode h).put) ?_)
  unfold run Extension.key Extension.allocated
  rw [splitLaw]
  apply congrArg (proceed _)
  funext u
  let v := Extension.inflate p u
  have e := anchors_law h P (generated P f z) K T F v
  have l : (anchors h P (generated P f z) K T F v).size = Extension.gap p := by
    change Fintype.card (Fin p.W)*columnBits p = _
    rw [Fintype.card_fin]
    rfl
  rw [FiniteSampler.Draw.law,l] at e
  dsimp only
  rw [← e,PMF.map_comp]
  rfl

theorem retryLaw {C : Circuit (ColumnRetry.core h P (generated P f z) r a).keyGen}
    (ok : Size h (ColumnRetry.allocation p r) (retryWork p k a r) (retryRun h z a r) C)
    (F : BP p) (K : PK p) (T : Trap p) :
    let _ : NeZero p.q := ⟨h.hq.ne'⟩
    (program C).compile.run ((input h).code.enc ((K,T),F)) =
      (proceed (Extension.extension a (Extension.encode p) (Extension.slots p) 5) fun u =>
        let v := Extension.inflate p u
        (independent fun i => ColumnRetry.accepted (output (target K T F v i) P
          (generated P f z)) r).map (fun y => y.bind (checkedKey v))).map (keyCode h).put := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  refine (onInput ok F K T).1.trans (congrArg (PMF.map (keyCode h).put) ?_)
  unfold retryRun ColumnRetry.key ColumnRetry.allocation
  rw [splitLaw]
  apply congrArg (proceed _)
  funext u
  let v := Extension.inflate p u
  have e := ColumnRetry.rows_law h P (generated P f z) r F K T v
  have l : (ColumnRetry.rows h P (generated P f z) r F K T v).size = ColumnRetry.region p r := by
    change Fintype.card (Fin p.W)*(r*columnBits p) = _
    rw [Fintype.card_fin]
    rfl
  rw [FiniteSampler.Draw.law,l] at e
  dsimp only
  rw [← e,PMF.map_comp]
  rfl

end Indexed
end
end ExpLUTSaved.KeyNet
