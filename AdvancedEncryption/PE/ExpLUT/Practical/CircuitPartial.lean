import PE.ExpLUT.Practical.CircuitRing
import PE.ExpLUT.Practical.CircuitFinite

/-! Composition with one physical success bit per partial result. On failure
the data wires may hold any word. The continuation always has the same cost. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.RingNet
open Net Cslib BlockSampler
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {S : Type} {G H : Ctx S} {q n m k u : ℕ}

variable {α β : Type} {W : Ctx S → (S → α) → Prop} {V : Ctx S → (S → β) → Prop}
  {x : S → Option α} {v : ℕ}

def Ready (W : Ctx S → (S → α) → Prop) (G : Ctx S) (x : S → Option α) :=
  Known G (fun t => (x t).isSome) ∧
    ∃ a, W G a ∧ ∀ t, (x t).isSome → x t = some (a t)

def Build (G : Ctx S) (u : ℕ) (W : Ctx S → (S → α) → Prop) (x : S → Option α) :=
  ∃ H, Plan G H u ∧ Ready W H x

theorem Build.ret {a : S → α} (w : W G a) : Build G u W (fun t => some (a t)) :=
  ⟨_,Plan.nil.weaken (Nat.zero_le _),kc true,a,w,fun _ _ => rfl⟩

theorem Build.purePlan {a : S → α} (h : ∃ H, Plan G H u ∧ W H a) :
    Build G u W (fun t => some (a t)) := by
  obtain ⟨_,p,w⟩ := h
  exact ⟨_,p,kc true,a,w,fun _ _ => rfl⟩

theorem Build.bind (a : Build G u W x) (st : Stable V) {f : S → α → Option β}
    (b : ∀ H, G ⊆ H → ∀ y, W H y → Build H v V (fun t => f t (y t))) :
    Build G (u+v+1) V (fun t => (x t).bind (f t)) := by
  obtain ⟨_,p,k,y,w,e⟩ := a
  obtain ⟨_,r,j,z,d,h⟩ := b _ p.sub y w
  obtain ⟨_,s,o⟩ := gate (k.up r) j (· && ·)
  refine ⟨_,(p.seq r).seq s,?_,z,st s.sub d,?_⟩
  · convert o using 1
    funext t
    by_cases a : (x t).isSome
    · simp [e t a]
    · simp [Option.not_isSome_iff_eq_none.mp a]
  · intro t hr
    by_cases a : (x t).isSome
    · simp only [e t a, Option.bind_some] at hr ⊢
      exact h t hr
    · simp [Option.not_isSome_iff_eq_none.mp a] at hr

theorem allFlags {a : S → Fin n → Bool} (h : ∀ i, Known G (fun t => a t i)) :
    ∃ H, Plan G H n ∧ Known H (fun t => decide (∀ i, a t i)) := by
  suffices ∀ l : Finset (Fin n), ∃ H, Plan G H l.card ∧
      Known H (fun t => decide (∀ i ∈ l, a t i)) by
    simpa using this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨_,.nil,by convert kc true using 1; funext t; simp⟩
  | @insert i l hi ih =>
    obtain ⟨_,p,w⟩ := ih
    obtain ⟨_,r,k⟩ := gate ((h i).up p) w (· && ·)
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_,p.seq r,?_⟩
    convert k using 1
    funext t
    apply Bool.eq_iff_iff.mpr
    simp

def rows (n u : ℕ) := n*u+n

theorem collect (st : Stable W) {a : S → Fin n → Option α}
    (b : ∀ i, ∀ H, G ⊆ H → Build H u W (fun t => a t i)) :
    Build G (rows n u) (Vec n W) (fun t => gather (a t)) := by
  have sr : Stable (Ready W) := by
    rintro _ _ e _ ⟨k,y,w,h⟩
    exact ⟨k.inc e,y,st e w,h⟩
  obtain ⟨H,p,w⟩ := vector sr (x := a) b
  obtain ⟨_,r,k⟩ := allFlags (a := fun t i => (a t i).isSome) (fun i => (w i).1)
  choose y d h using fun i => (w i).2
  refine ⟨_,p.seq r,?_,fun t i => y i t,fun i => st r.sub (d i),?_⟩
  · convert k using 1
    funext t
    dsimp only [gather]
    split
    · next e => exact (decide_eq_true e).symm
    · next e => exact (decide_eq_false e).symm
  · intro t
    dsimp only [gather]
    split
    · rename_i he
      intro _
      congr 1
      funext i
      exact Option.get_of_eq_some _ (h i t (he i))
    · simp

def residueCost (k : ℕ) := 128*Residue.trialCost + 65*4 + 65*modStep k + addCost k

variable {D : Ctx (Tape m)} [NeZero q]
theorem sampled (hq : q ≤ 2^k) (h : src m ⊆ D) (i d : ℕ) (hi : i+Residue.ub ≤ m) :
    Build D (residueCost k) Z
      (fun t => (FinitePE.bounded t.val i d).map (fun j : ℕ => (j : ZMod q))) := by
  let a (t : Tape m) := Residue.bounded t.val i d
  obtain ⟨_,p,w,hf⟩ := Residue.bounded_net i d hi h
  obtain ⟨_,r,b⟩ := less (wc 0) w (fun _ => by decide) hf
  obtain ⟨_,s,x⟩ := cast hq (w.up r) hf
  obtain ⟨_,u,y⟩ := plus hq x (zc (-1))
  change Build D (residueCost k) Z (fun t => Option.map (Nat.cast : ℕ → ZMod q) (a t))
  refine ⟨_,((p.seq r).seq s).seq u,?_,_,y,?_⟩
  · convert b.up (s.seq u) using 1
    funext t
    change ((a t).map (Nat.cast : ℕ → ZMod q)).isSome = decide (0 < Residue.tag (a t))
    cases a t <;> simp [Residue.tag]
  · intro t
    change ((a t).map (Nat.cast : ℕ → ZMod q)).isSome → (a t).map (Nat.cast : ℕ → ZMod q) = some ((Residue.tag (a t) : ZMod q) + -1)
    cases a t <;> simp [Residue.tag]

def crtCost (n l k : ℕ) :=
  rows l (rows n (residueCost k)) + n*(l*(mulCost k+addCost k)) + 1

theorem crt (hq : q ≤ 2^k) (h : src m ⊆ D) (basis : List ℕ) (i : ℕ)
    (hi : i + basis.length*n*Residue.ub ≤ m) :
    Build D (crtCost n basis.length k) (Vec n Z)
      (fun t => FinitePE.rns n q basis t.val i) := by
  let a (t : Tape m) (j : Fin basis.length) (s : Fin n) :=
    FinitePE.bounded t.val (i+(j.val*n+s.val)*FinitePE.ub) (basis.get j)
  let w (j : Fin basis.length) :=
    let l := basis.get j
    let c := q/l
    c * ((c : ZMod l)⁻¹).val
  let x (t : Tape m) := gather fun j => gather fun s => (a t j s).map (fun z : ℕ => (z : ZMod q))
  have b : Build D (rows basis.length (rows n (residueCost k))) (Vec basis.length (Vec n Z)) x := by
    apply collect (sv n sz)
    intro j H e
    apply collect sz
    intro s K r
    apply sampled hq ((h.trans e).trans r)
    apply Residue.span i _ _ _ hi
    have := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at this
    omega
  have eq (t : Tape m) : FinitePE.rns n q basis t.val i =
      (x t).bind (fun y => some (fun s => ∑ j, (w j : ZMod q) * y j s)) := by
    have gm {l : ℕ} {α β : Type} (u : Fin l → Option α) (f : α → β) :
        (gather fun j => (u j).map f) = (gather u).map (fun y j => f (y j)) := by
      unfold gather
      by_cases hh : ∀ j, (u j).isSome
      · rw [dite_eq_left hh,dite_eq_left (by simpa using hh)]
        simp
      · rw [dite_eq_right hh,dite_eq_right (by simpa using hh)]
        rfl
    have row (j) := gm (a t j) (fun z : ℕ => (z : ZMod q))
    unfold x
    rw [congrArg gather (funext row)]
    rw [gm (fun j => gather (a t j)) (fun (y : Fin n → ℕ) s => (y s : ZMod q))]
    change (gather (fun j => gather (a t j))).bind
      (fun y => some (fun s => ∑ j, ((w j * y j s : ℕ) : ZMod q))) = _
    cases gather (fun j => gather (a t j)) <;> simp
  simp only [eq]
  apply Build.bind b (sv n sz)
  intro H _ y hy
  apply Build.purePlan
  apply vector sz
  intro s K e
  apply sum hq
  intro j L r
  exact times hq (zc _) (sz (e.trans r) (hy j s))

end
end ExpLUTSaved.RingNet
