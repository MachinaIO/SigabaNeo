import PE.ExpLUT.Practical.CircuitUniformDraw

/-! Composition with one physical success bit per partial result. On failure
the data wires may hold any word. The continuation always has the same cost. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Net Cslib BlockSampler
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {S : Type} {G H : Ctx S} {q n m k u : ℕ}

variable {α β : Type} {W : Ctx S → (S → α) → Type} {V : Ctx S → (S → β) → Type}
  {x : S → Option α} {v : ℕ}

def Ready (W : Ctx S → (S → α) → Type) (G : Ctx S) (x : S → Option α) :=
  Known G (fun t => (x t).isSome) ×'
    Σ a, W G a ×' ∀ t, (x t).isSome → x t = some (a t)

def Build (G : Ctx S) (u : ℕ) (W : Ctx S → (S → α) → Type) (x : S → Option α) :=
  Σ H, Plan G H u ×' Ready W H x

def Build.ret {a : S → α} (w : W G a) : Build G u W (fun t => some (a t)) :=
  ⟨_,Plan.nil.weaken (Nat.zero_le _),kc true,a,w,fun _ _ => rfl⟩

def Build.purePlan {a : S → α} (h : Σ H, Plan G H u ×' W H a) :
    Build G u W (fun t => some (a t)) := by
  obtain ⟨_,p,w⟩ := h
  exact ⟨_,p,kc true,a,w,fun _ _ => rfl⟩

@[macro_inline] def Build.bind (a : Build G u W x) (st : Stable V) {f : S → α → Option β}
    (b : ∀ H, G ≼ₛ H → ∀ y, W H y → Build H v V (fun t => f t (y t))) :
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

def flagsCore {a : Erased (S → Fin n → Bool)} (h : ∀ i, Known G (fun t => a.out t i)) :
    Σ H, Plan G H n ×' Known H (fun t => decide (∀ i, a.out t i)) := by
  induction n with
  | zero => exact ⟨_,.nil,by convert kc true using 1⟩
  | succ n ih =>
    have ih' := @ih (Erased.mk (fun t i => a.out t i.succ))
    rw [Erased.out_mk] at ih'
    obtain ⟨_,p,w⟩ := ih' (fun i => h i.succ)
    obtain ⟨_,r,k⟩ := gate ((h 0).up p) w (· && ·)
    refine ⟨_,p.seq r,?_⟩
    convert k using 1
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [Fin.forall_fin_succ]

@[macro_inline] def allFlags {a : S → Fin n → Bool} (h : ∀ i, Known G (fun t => a t i)) :
    Σ H, Plan G H n ×' Known H (fun t => decide (∀ i, a t i)) := by
  have f := flagsCore (G := G) (a := Erased.mk a)
  rw [Erased.out_mk] at f
  exact f h

def many (P : Fin n → Ctx S → Type)
    (st : ∀ i, ∀ ⦃D H⦄, D ≼ₛ H → P i D → P i H)
    (step : ∀ i, ∀ H, G ≼ₛ H → Σ K, Plan H K u ×' P i K) :
    Σ H, Plan G H (n*u) ×' ∀ i, P i H := by
  induction n with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨_,p,w⟩ := ih (fun i => P i.succ) (fun i => st i.succ) (fun i => step i.succ)
    obtain ⟨_,r,v⟩ := step 0 _ p.sub
    rw [Nat.succ_mul]
    refine ⟨_,p.seq r,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact v
    | succ i => exact st i.succ r.sub (w i)

def rows (n u : ℕ) := n*u+n

@[macro_inline] def collect (st : Stable W) {a : S → Fin n → Option α}
    (b : ∀ i, ∀ H, G ≼ₛ H → Build H u W (fun t => a t i)) :
    Build G (rows n u) (Vec n W) (fun t => gather (a t)) := by
  let P (i : Fin n) (H : Ctx S) := Ready W H (fun t => a t i)
  have sr : ∀ i, ∀ ⦃D H⦄, D ≼ₛ H → P i D → P i H := by
    rintro _ _ _ e ⟨k,y,w,h⟩
    exact ⟨k.inc e,y,st e w,h⟩
  obtain ⟨H,p,w⟩ := many P sr b
  obtain ⟨_,r,k⟩ := allFlags (a := fun t i => (a t i).isSome) (fun i => (w i).1)
  let y i := (w i).2.1
  let d i := (w i).2.2.1
  have h i := (w i).2.2.2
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

variable {D : Ctx S} {coin : S → List Bool} [NeZero q]
def sampled (hq : q ≤ 2^k) (h : Bus D m coin) (i d : ℕ) (hi : i+Residue.ub ≤ m) :
    Build D (residueCost k) Z
      (fun t => (FinitePE.bounded (coin t) i d).map (fun j : ℕ => (j : ZMod q))) := by
  let a (t : S) := Residue.bounded (coin t) i d
  obtain ⟨_,p,w,hf⟩ := Draw.bounded_net i d hi h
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

def crt (hq : q ≤ 2^k) (h : Bus D m coin) (basis : List ℕ) (i : ℕ)
    (hi : i + basis.length*n*Residue.ub ≤ m) :
    Build D (crtCost n basis.length k) (Vec n Z)
      (fun t => FinitePE.rns n q basis (coin t) i) := by
  let a (t : S) (j : Fin basis.length) (s : Fin n) :=
    FinitePE.bounded (coin t) (i+(j.val*n+s.val)*FinitePE.ub) (basis.get j)
  let w (j : Fin basis.length) :=
    let l := basis.get j
    let c := q/l
    c * ((c : ZMod l)⁻¹).val
  let x (t : S) := gather fun j => gather fun s => (a t j s).map (fun z : ℕ => (z : ZMod q))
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
  have eq (t : S) : FinitePE.rns n q basis (coin t) i =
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
end ExpLUTSaved.Uniform.RingNet
