import PE.ExpLUT.Practical.FiniteInstances

/-! Public projection of the joint evaluation and specialization to
the fixed one-query experiment in Compact.Schedule. -/
namespace AdvancedEncryption.ExpLUT.Practical.FinitePE
open Compact SigabaNeo.Lattices Cslib
noncomputable section
variable {p : Params}
set_option maxHeartbeats 1200000

private theorem fold_project {α β ι : Type} (f : α × β → ι → α × β)
    (g : α → ι → α) (xs : List ι) (a : α × β)
    (h : ∀ y i, (f y i).1 = g y.1 i) :
    (xs.foldl f a).1 = xs.foldl g a.1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, List.foldl_cons, ih, h]

theorem route_public (K : PK p) (C : CT p) (A : Pair p) (e : ℕ) :
    (route K C A e).1 = branch (toPublic K) A.1 e := by
  unfold route branch
  apply fold_project
  intro B i
  dsimp only
  split <;> rfl

def evalPublic (K : PK p) (F : BP p) : Mat p :=
  (List.finRange F.depth).foldl (fun A i =>
    let B := mulPK (toPublic K) (F.read i) A
    fun r j => ∑ e : Fin p.W,
      product p (branch (toPublic K) B e) (lut F i e) r j) (toPublic K).init

theorem projection (K : PK p) (C : CT p) (F : BP p) :
    (evaluate K C F).1 = evalPublic K F := by
  unfold evaluate evalPublic
  apply fold_project
  intro y i
  dsimp only
  simp only [route_public]
  rfl

theorem cache_independent (K : PK p) (C : CT p) (F : BP p) :
    (evaluate K C F).1 = (evaluate K 0 F).1 := by rw [projection, projection]

def firstQuery (he : 0 < p.ell) (ht : 0 < p.tMax) (hw : 2 ≤ p.w) : BP p where
  depth := 1
  positive := by decide
  bound := ht
  read _ := ⟨0,he⟩
  table _ j := ⟨query (j.val / p.w), by unfold query; split <;> omega⟩

theorem firstQuery_result (he : 0 < p.ell) (ht : 0 < p.tMax) (hw : 2 ≤ p.w)
    (width : p.W = p.w*p.alphabet) (x : Attr p) :
    (firstQuery he ht hw).result x = query (x ⟨0,he⟩).val := by
  have hw' : 0 < p.w := by omega
  have h : p.w * (x ⟨0,he⟩).val < p.W := width.symm ▸ Nat.mul_lt_mul_of_pos_left
    (x ⟨0,he⟩).isLt hw'
  simp only [BP.result, firstQuery, show List.finRange 1 = [0] by decide, List.foldl_cons,
    List.foldl_nil, zero_add, BP.lookup, dite_eq_left h, Nat.mul_div_cancel_left _ hw']

theorem firstQuery_pk (K : PK p) (C : CT p)
    (he : 0 < p.ell) (ht : 0 < p.tMax) (hw : 2 ≤ p.w) :
    (evaluate K C (firstQuery he ht hw)).1 = evalPK (toPublic K) := by
  rw [projection]
  simp only [evalPublic, firstQuery, show List.finRange 1 = [0] by decide, List.foldl_cons,
    List.foldl_nil, lut, Fin.val_zero, zero_add, ite_true, BP.lookup, Fin.isLt, dite_eq_left]
  rfl

open BlockSampler SpectralSampler PreimageSampling

/-- The issued key law observed from the literal machine, with the extension
sample shared by the row targets and all aborts retained. -/
theorem tm_columns (H : Fits p) (P : Profile p) (D : Tables p)
    (F : BP p) (K : PK p) (T : Trap p) :
    let _ : NeZero p.q := ⟨H.hq.ne'⟩
    (core H P factors D).tmKeyGen.run
      (((masterCode H).pair (bpCode p)).code.enc ((K,T),F)) =
        (proceed (extensionDraw p factors).law fun v =>
          (independent fun i => output (target K T F v i) P D).map
            (fun a => a.bind (checkedKey v))).map (keyCode H).put := by
  intro inst
  refine Eq.trans ?_ (congrArg (PMF.map (keyCode H).put) (keyGen_law H P factors D F K T))
  exact encoded_law ((masterCode H).pair (bpCode p)) (keyCode H) (keyBits p)
    (fun a => keyGen H P factors D a.2 a.1.1 a.1.2) ((K,T),F)

#print axioms tm_columns
#print axioms route_public
#print axioms projection
#print axioms cache_independent
#print axioms firstQuery_result
#print axioms firstQuery_pk
end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
