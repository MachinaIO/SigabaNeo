import SigabaNeoStd.GPU.PTX.Block.Warps
import SigabaNeoStd.GPU.PTX.Block.Sends

/-! # Disjoint strided loops, including in-place updates

The body for index i can read the same cells it writes. Neither the next
iteration nor another lane may depend on those writes before a barrier.
The read-only part can include tables and kernel arguments. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec Scalar

namespace Scalar

/-- Retain a trailing list of unmodified registers at a symbolic cut. -/
scoped macro "kept%" n:num : term => do
  let mut tail ← `(True.intro)
  for _ in [:n.getNat] do tail ← `(⟨rfl,$tail⟩)
  return tail

end Scalar

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {a b s z : Thread}
  {R S W U : Loc → Prop}

theorem Lane.read (h : Lane P t R M N s z W) (sub : ∀ l, R l → S l) :
    Lane P t S M N s z W := Spec.inputs h sub

theorem Lane.later (h : Lane P t R M N s a W) (k : Lane P t S M N a z blank)
    (sub : ∀ l, S l → R l) (free : ∀ l, W l → ¬ S l) : Lane P t R M N s z W := by
  simpa only [blank,or_false] using h.follow k sub free

theorem Lane.pureEnd (h : Lane P t R M N s a W) (k : Lane P t blank M N a z blank) :
    Lane P t R M N s z W := h.later k (fun _ e => e.elim) (fun _ _ e => e.elim)

namespace Stride

def stripe (f : ℕ → Loc → Prop) (n m k : ℕ) (l : Loc) :=
  ∃ j, k+m*j < n ∧ f (k+m*j) l

def access (S : Loc → Prop) (r : ℕ → Loc → Prop) (i : ℕ) (l : Loc) := S l ∨ r i l

def reads (S : Loc → Prop) (r : ℕ → Loc → Prop) (n m k : ℕ) (l : Loc) :=
  S l ∨ stripe r n m k l

structure Independent (n : ℕ) (S : Loc → Prop) (r w : ℕ → Loc → Prop) : Prop where
  free : ∀ i < n, ∀ l, w i l → ¬S l
  separate : ∀ i < n, ∀ j < n, ∀ l, w i l → r j l ∨ w j l → i = j

variable {n m k : ℕ} {r w : ℕ → Loc → Prop} {l : Loc}

theorem next {f : ℕ → Loc → Prop} (hk : k < n) :
    stripe f n m k = (fun l => f k l ∨ stripe f n m (k+m) l) := by
  funext l
  apply propext
  constructor
  · rintro ⟨_|j,h,a⟩
    · exact .inl (by simpa using a)
    · exact .inr ⟨j,by simpa [Nat.mul_succ,add_assoc,add_comm,add_left_comm] using h,
        by simpa [Nat.mul_succ,add_assoc,add_comm,add_left_comm] using a⟩
  · rintro (a|⟨j,h,a⟩)
    · exact ⟨0,by simpa using hk,by simpa using a⟩
    · exact ⟨j+1,by simpa [Nat.mul_succ,add_assoc,add_comm,add_left_comm] using h,
        by simpa [Nat.mul_succ,add_assoc,add_comm,add_left_comm] using a⟩

theorem empty {f : ℕ → Loc → Prop} (hk : n ≤ k) : stripe f n m k = blank := by
  funext l
  exact propext ⟨fun ⟨_,h,_⟩ => by omega,fun e => e.elim⟩

theorem Independent.loop (d : Independent n S r w) (hm : 0 < m)
    (I : ℕ → Thread → Prop) (finish : Thread → Prop)
    (step : ∀ i < n, ∀ x, I i x → ∃ y, Lane P t (access S r i) M N x y (w i) ∧ I (i+m) y)
    (stop : ∀ i, n ≤ i → ∀ x, I i x → finish x)
    (start : I k s) :
    ∃ z, Lane P t (reads S r n m k) M N s z (stripe w n m k) ∧ finish z := by
  suffices ∀ f, n ≤ k+f → ∃ z, Lane P t (reads S r n m k) M N s z
      (stripe w n m k) ∧ finish z from this n (Nat.le_add_left ..)
  intro f
  induction f generalizing k s with
  | zero =>
    intro h
    have e : n ≤ k := by omega
    rw [empty e]
    exact ⟨_,Lane.nil _,stop _ e _ start⟩
  | succ f ih =>
    intro h
    by_cases e : k < n
    · obtain ⟨x,a,hx⟩ := step k e s start
      obtain ⟨y,b,hy⟩ := ih hx (by omega)
      rw [next e]
      refine ⟨y,Lane.follow (a.read ?_) b ?_ ?_,hy⟩
      · rintro l (g|g)
        · exact .inl g
        · exact .inr ⟨0,by simpa,by simpa⟩
      · rintro l (g|g)
        · exact .inl g
        · exact .inr (by rw [next e]; exact .inr g)
      · rintro l wl (g|⟨j,hj,g⟩)
        · exact d.free k e l wl g
        · have := d.separate _ e _ hj l wl (.inl g)
          omega
    · rw [empty (not_lt.mp e)]
      exact ⟨_,Lane.nil _,stop _ (not_lt.mp e) _ start⟩

variable {p : ℕ} {c : Fin p} {P : Machine (Fin p × Fin m)} {x : State (Fin p × Fin m)}

theorem Independent.block (d : Independent n S r w) (hm : 0 < m)
    (input : ∀ l, S l → R l) (more : ∀ i < n, ∀ l, r i l → R l)
    (writes : ∀ l, W l ↔ ∃ i < n, w i l)
    (post : Fin m → Thread → Prop)
    (lanes : ∀ i : Fin m, ∃ y,
      Lane P (c,i) (reads S r n m i) x.mem N (x.thread (c,i)) y (stripe w n m i) ∧ post i y)
    (idle : ∀ i y, post i y → Waiting P 0 (c,i) y) :
    ∃ v : Fin p × Fin m → Thread, Spec P (fun t => t.1 = c) 0 R W x ⟨v,N⟩ ∧
      ∀ i : Fin m, post i (v (c,i)) := by
  choose f run endAt using lanes
  let v (t : Fin p × Fin m) := f t.2
  have partition : Partition (fun t : Fin p × Fin m => t.1 = c) R W
      (fun i t => t = (c,i)) (fun i => reads S r n m i.val) (fun i => stripe w n m i.val) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨b,i⟩; simp
    · rintro i j _ rfl e
      exact (Prod.mk.inj e).2
    · rintro i l (a|⟨j,hj,a⟩)
      · exact input _ a
      · exact more _ hj _ a
    · intro l
      rw [writes]
      constructor
      · rintro ⟨i,hi,a⟩
        exact ⟨⟨i%m,Nat.mod_lt _ hm⟩,i/m,by simpa [Nat.mod_add_div] using hi,
          by simpa [Nat.mod_add_div] using a⟩
      · rintro ⟨i,j,hj,a⟩
        exact ⟨_,hj,a⟩
    · rintro i j l ⟨a,ha,u⟩ ((s|⟨b,hb,v⟩)|⟨b,hb,v⟩)
      · exact (d.free _ ha l u s).elim
      · have e := d.separate _ ha _ hb l u (.inl v)
        exact Fin.ext (by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] using congrArg (· % m) e)
      · have e := d.separate _ ha _ hb l u (.inr v)
        exact Fin.ext (by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] using congrArg (· % m) e)
  refine ⟨v,Spec.parallel partition ?_ ?_,endAt⟩
  · exact fun i => (run i).toSpec rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨j,i⟩ h
    change j = c at h
    subst j
    exact idle _ _ (endAt i)

end Stride
end PtxSym.Block
