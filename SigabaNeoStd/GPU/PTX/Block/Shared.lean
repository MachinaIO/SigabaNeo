import SigabaNeoStd.GPU.PTX.Block.Layout
import SigabaNeoStd.GPU.PTX.Block.VectorWrite

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A shared memory array and the byte addresses it occupies. Vector
accesses require alignment at their entire width. -/

structure Shared (e : Env Reg Loc) (name : String) (c base size : ℕ) : Prop where
  locate : ∀ i al, i < size → 0 < al → 16 % al = 0 → i % al = 0 →
    e.locate (.sp .shared) al (base+i) = some (sharedLoc name c i)

def locations (name : String) (c w start : ℕ) :=
  (List.range w).map fun j => sharedLoc name c (start+j)

variable {name : String} {c base size w n off : ℕ} {e : Env Reg Loc}

private theorem map_range {α : Type} {f : ℕ → Option α} {g : ℕ → α}
    {k : ℕ} (h : ∀ i < k, f i = some (g i)) :
    (List.range k).mapM f = some ((List.range k).map g) := by
  suffices ∀ l : List ℕ, (∀ i ∈ l, i < k) → l.mapM f = some (l.map g) by
    exact this _ fun _ hi => List.mem_range.mp hi
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro all
    simp only [List.mapM_cons,h _ (all i List.mem_cons_self),
      ih (fun j hj => all j (List.mem_cons_of_mem _ hj)),List.map_cons]
    rfl

/-- The aligned vector check is the same for named shared and local arrays. -/
theorem alignedElements {sp : Win} {atByte : ℕ → Loc}
    (lookup : ∀ i al, i < size → 0 < al → 16 % al = 0 → i % al = 0 →
      e.locate sp al (base+i) = some (atByte i))
    (hw : 0 < w*n) (ha : 16 % (w*n) = 0) (ho : off % (w*n) = 0)
    (hb : off+w*n ≤ size) :
    e.elems sp w n (base+off) =
      some ((List.range n).map fun i => (List.range w).map fun j => atByte (off+i*w+j)) := by
  have loc := lookup off (w*n) (by omega) hw ha ho
  unfold Env.elems
  simp only [loc,Option.isSome_some,guard,↓reduceIte,Option.bind,Bind.bind,Option.pure_def]
  apply map_range
  intro i hi
  apply map_range
  intro j hj
  rw [Nat.add_assoc base, Nat.add_assoc base]
  exact lookup _ 1 (by nlinarith) (by decide) (by decide) (Nat.mod_one _)

theorem Shared.elements (map : Shared e name c base size)
    (hw : 0 < w*n) (ha : 16 % (w*n) = 0) (ho : off % (w*n) = 0)
    (hb : off+w*n ≤ size) :
    e.elems (.sp .shared) w n (base+off) =
      some ((List.range n).map fun i => locations name c w (off+i*w)) := by
  exact alignedElements map.locate hw ha ho hb

theorem Shared.single (map : Shared e name c base size)
    (hw : 0 < w) (ha : 16 % w = 0) (ho : off % w = 0) (hb : off+w ≤ size) :
    e.elems (.sp .shared) w 1 (base+off) = some [locations name c w off] := by
  simpa using map.elements (n := 1) (w := w) (off := off) (by simpa) (by simpa)
    (by simpa) (by simpa)

theorem Shared.only {d : KDecoded} {ℓ : KLaunch} {t : ℕ}
    (one : (d.vars ℓ.dyn).vars.filter (·.space == .shared) = [⟨name,.shared,base,size,16,[]⟩])
    (shape : ℓ.cluster = (1,1,1)) (hwin : base + size ≤ 2^24) :
    Shared (ℓ.env d c t) name c base size := by
  constructor
  intro i al hi _ ha hd
  change (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .shared) _ _ = _
  have small : base+i < Lachesis.PTX.ctaSharedWindow := by unfold Lachesis.PTX.ctaSharedWindow;omega
  simp only [Vars.locateIn,rank_zero ℓ.clusters shape c,Nat.div_eq_of_lt small,
    Nat.mod_eq_of_lt small,↓reduceIte,Vars.locate,one,List.findSome?_cons]
  simp [show base+i < base+size by omega, ha, hd,sharedLoc]

end PtxSym.Block
