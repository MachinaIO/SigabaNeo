import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Feed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Rows

/-!
# Collecting independent vectors into physical rows

Each warp or column is evaluated once. The permutation from its
private order to the output buffer is public wiring. Failure is
propagated before the succeeding stage observes any coefficients.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric

variable {C : Context} {r : C.Input} {m n k a d p : ℕ} {α : Type}

def Represents (r : C.Input) (v : Result C m) (encode : α → BitVec (64*m)) (out : Option α) :=
  (ok v).test r = out.isSome ∧ ∀ z, out = some z → (values v).bits r = encode z

theorem Represents.transport {D : Context} {s : D.Input} {u : Result D m} {v : Result C m}
    {f : α → BitVec (64*m)} {out : Option α} (h : Represents r v f out)
    (hu : u.bits s = v.bits r) : Represents s u f out := by
  unfold Represents ok values at *
  simp only [isSet_eq, Word.bits_slice, hu] at *
  exact h

theorem Stores.atIndex {y : Result C m} {v : Option (ZV m)} (hs : Stores r y id v)
    (h : v.isSome) (i : Fin m) : (atBlock (values y) 64 i.val).bits r =
      BitVec.ofInt 64 (v.get h i) := by
  obtain ⟨x,he,hx⟩ := hs.2 _ (Option.some_get h).symm
  rw [atBlock_eq, hx, show x = v.get h from he]

def assemble (index : Fin k → Fin n × Fin m) (x : Fin n → Result C m) : Result C k :=
  (tabulate n x).share (.constant 0 0) fun a _ ↦
    let v := fun i : Fin n ↦ atBlock a (1+64*m) i.val
    let valid := allFlags (.refl _) (fun i ↦ ok (v i))
    (flagWord valid).cat (tabulate k fun j ↦
      atBlock (values (v (index j).1)) 64 (index j).2.val)

theorem assemble_eq (index : Fin k → Fin n × Fin m) (order : Fin a × Fin m ≃ Fin p)
    (e : Fin n ≃ Fin a) (encode : ZV p → BitVec (64*k))
    {x : Fin n → Result C m} {v : Fin a → Option (ZV m)}
    (hx : ∀ i, Stores r (x i) id (v (e i)))
    (he : ∀ y, encode (blocks order y) = arrayBits k (fun j ↦
      BitVec.ofInt 64 (y (e (index j).1) (index j).2))) :
    Represents r (assemble index x) encode ((collect v).map (blocks order)) := by
  unfold assemble
  obtain ⟨D,s,u,z,hu,_,hw⟩ := share_view (tabulate n x) (.constant 0 0)
    (fun u _ ↦ (flagWord (allFlags (.refl _) fun i : Fin n ↦
      ok (atBlock u (1+64*m) i.val))).cat (tabulate k fun j ↦
        atBlock (values (atBlock u (1+64*m) (index j).1.val)) 64 (index j).2.val)) r
  refine Represents.transport ?_ hw
  let ys := fun i : Fin n ↦ atBlock u (1+64*m) i.val
  have hs (i : Fin n) : Stores s (ys i) id (v (e i)) := by
    apply (hx i).transport
    unfold ys
    rw [atBlock_eq, hu, tabulate_eq (x := fun j ↦ (x j).bits r) (fun _ ↦ rfl)]
    exact arrayBits_at _ i
  have ht : (allFlags (.refl _) (fun i ↦ ok (ys i))).test s = true ↔ ∀ j, (v j).isSome := by
    rw [allFlags_eq]
    simp only [fun i ↦ (hs i).1]
    exact (e.surjective.forall (p := fun j ↦ (v j).isSome = true)).symm
  rw [collect]
  split
  · next h =>
    refine ⟨by rw [ok_cat]; exact ht.mpr h, ?_⟩
    intro y hy
    cases Option.some.inj hy
    rw [he, values_cat]
    exact tabulate_eq (fun j ↦ (hs (index j).1).atIndex (h _) (index j).2)
  · next h =>
    refine ⟨by rw [ok_cat]; exact Bool.eq_false_iff.mpr (mt ht.mp h), ?_⟩
    simp

variable {b w : ℕ} {pub : Public w} {t : Secret w}

def whiteIndex (w : ℕ) (i : Fin ((136+w)*1024)) : Fin ((136+w)*8) × Fin 128 :=
  finProdFinEquiv.symm ⟨i.val, by omega⟩

theorem whiteIndex_eq (w : ℕ) (i : Fin ((136+w)*1024)) :
    (whiteOrder w).symm (outputOrder w i) = whiteIndex w i := by
  simp only [whiteOrder, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rfl

def whiteArray (b w : ℕ) (a : Feed C (((136+w)*8)*Layout.warpWords b)) :
    Result C ((136+w)*1024) :=
  assemble (whiteIndex w) fun i ↦ whiteWarp b (eachPart a i)

theorem whiteArray_eq (h : Generated b pub t)
    {a : Feed C (((136+w)*8)*Layout.warpWords b)}
    {v : Words64 (((136+w)*8)*Layout.warpWords b)} (ha : Reads r a v) :
    Represents r (whiteArray b w a) (rowBits finSumFinEquiv)
      (Run.white h (Layout.rows ((136+w)*8) (Layout.warp b) v)) := by
  unfold Run.white Run.array whiteArray
  apply assemble_eq _ _ (Equiv.refl _)
  · intro i
    exact whiteWarp_eq h.base (v := fun j ↦ v (finProdFinEquiv (i,j))) (fun j ↦ ha _)
  · intro y
    change arrayBits _ (fun i ↦ BitVec.ofInt 64 (blocks (whiteOrder w) y (outputOrder w i))) = _
    simp only [blocks_apply, whiteIndex_eq]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
