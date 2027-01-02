import SigabaNeoStd.GPU.PTX.Block.Word
import SigabaNeoStd.GPU.PTX.Block.Route
import SigabaNeoStd.GPU.PTX.Resident

/-!
# In-place operations on strided arrays

Each active thread owns one word. The coverage condition accounts for every
changed address, so that a subsequent kernel can read the unchanged gaps too.
-/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec Scalar

variable {M : Mem} {k b w : ℕ} {select : ℕ → Bool} {f : ℕ → ℕ}

def paint (M : Mem) (k b w : ℕ) (select : ℕ → Bool) (f : ℕ → ℕ) : Mem
  | .heap a j =>
    if a = k ∧ b ≤ j ∧ select ((j-b)/w) then
      .num (bits (f ((j-b)/w)) (8*((j-b)%w)) 8)
    else M (.heap a j)
  | l => M l

theorem paint_eq {i : ℕ} (hi : select i) (l : Loc) (atAddr : bytes k (b+w*i) w l) :
    put M k (b+w*i) w (f i) l = paint M k b w select f l := by
  obtain ⟨j,hj,rfl⟩ := atAddr
  rw [hit _ _ _ _ _ hj]
  have quo : (w*i+j)/w = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hj,Nat.zero_add]
  simp only [paint,Nat.add_assoc,le_add_iff_nonneg_right,Nat.zero_le,Nat.add_sub_cancel_left,
    quo,hi,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,true_and,ite_true]

theorem paint_miss (l : Loc) (outside : ∀ i, select i → ¬bytes k (b+w*i) w l) (hw : 0 < w) :
    paint M k b w select f l = M l := by
  cases l with
  | heap a j =>
    simp only [paint]
    split
    · rename_i h
      have he := Nat.div_add_mod (j-b) w
      exact (outside _ h.2.2 ⟨(j-b)%w,Nat.mod_lt _ hw,by rw [h.1]; congr 1; omega⟩).elim
    · rfl
  | _ => rfl

def ContentsOK (m : Mem) := ∀ k j, ∃ b, m (.heap k j) = Contents.value b

theorem initial_ok (ℓ : KLaunch) (d : KDecoded) : ContentsOK (ℓ.init d) :=
  fun k j => by
    refine ⟨(ℓ.allocs[k]?).bind (·.init j),?_⟩
    change (match (ℓ.allocs[k]?).bind (·.init j) with
      | some n => Val.num n.val
      | none => Val.leftover) = _
    cases (ℓ.allocs[k]?).bind (·.init j) <;> rfl

theorem paint_ok (h : ContentsOK M) : ContentsOK (paint M k b w select f) := by
  intro a j
  simp only [paint]
  split
  · refine ⟨some ⟨_,?_⟩,rfl⟩
    exact Nat.mod_lt _ (by decide : 0 < 2^8)
  · exact h _ _

def snapshot (heap : List Alloc) (m : Mem) : Contents heap := fun i j =>
  match m (.heap i.val j.val) with
  | .num v => some ⟨v%256,Nat.mod_lt _ (by decide)⟩
  | _ => none

theorem handoff (heap : List Alloc) (h : ContentsOK M) :
    Contents.Handoff (snapshot heap M) M := by
  intro i j
  obtain ⟨b,hb⟩ := h i j
  unfold snapshot
  rw [hb]
  cases b with
  | none => rfl
  | some n =>
    simp only [Contents.value,Nat.mod_eq_of_lt n.isLt]

variable {T : Type} {P : Machine T} {idx : T → ℕ} {act : T → Prop} {extra : T → Loc → Prop}
  {C : List PInstr} {n : ℕ}

def owns (act : T → Prop) (idx : T → ℕ) (k b w : ℕ) (u : T) (l : Loc) :=
  act u ∧ bytes k (b+w*idx u) w l

theorem grid [Fintype T] (hw : 0 < w)
    (code : ∀ t, (P.env t).code = C) (free : independent C)
    (allowed : isWritableAllocIdx n k = true)
    (hit : ∀ t, act t → select (idx t))
    (cover : ∀ i, select i → ∃ t, act t ∧ idx t = i)
    (unique : ∀ t u, act t → act u → idx t = idx u → t = u)
    (separate : ∀ t u l, owns act idx k b w t l → extra u l → False)
    (active : ∀ t, act t →
      Retired P t (fun l => extra t l ∨ owns act idx k b w t l) (owns act idx k b w t)
        P.init (P.env t).start (put P.init k (b+w*idx t) w (f (idx t))))
    (inactive : ∀ t, ¬act t →
      Retired P t (fun l => extra t l ∨ owns act idx k b w t l) (owns act idx k b w t)
        P.init (P.env t).start P.init) :
    Total P n (fun x => Ended P x ∧ x.mem = paint P.init k b w select f) (initial P) := by
  refine Segment.grid (read:=fun t l => extra t l ∨ owns act idx k b w t l)
    (write:=owns act idx k b w) code free ?_ (fun _ _ => Or.inr) ?_ ?_ ?_
  · intro t
    by_cases ht : act t
    · obtain ⟨s,h,pc,safe⟩ := active t ht
      exact ⟨_,s,h,⟨pc.trans (congrArg List.length (code t)),safe⟩,
        fun l hl => paint_eq (hit _ ht) l hl.2⟩
    · obtain ⟨s,h,pc,safe⟩ := inactive t ht
      exact ⟨_,s,h,⟨pc.trans (congrArg List.length (code t)),safe⟩,
        fun _ hl => (ht hl.1).elim⟩
  · rintro t u l wt (read|wu)
    · exact (separate _ _ _ wt read).elim
    obtain ⟨ht,i,hi,rfl⟩ := wt
    obtain ⟨hu,j,hj,eq⟩ := wu
    have off := Nat.add_left_cancel (show b + (w*idx t+i) = b + (w*idx u+j) by
      simpa only [Nat.add_assoc] using (Loc.heap.inj eq).2)
    have div (a r : ℕ) (hr : r < w) : (w*a+r)/w = a := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hr,Nat.zero_add]
    exact unique _ _ ht hu (by rw [← div (idx t) i hi,off,div _ _ hj])
  · rintro _ _ ⟨_,_,_,rfl⟩
    exact allowed
  · intro l miss
    refine paint_miss l (fun i hi => ?_) hw
    obtain ⟨t,h,rfl⟩ := cover i hi
    exact fun atAddr => miss t ⟨h,atAddr⟩

end PtxSym.Block.Word
