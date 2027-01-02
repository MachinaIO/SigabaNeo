import SigabaNeoStd.Lattices.GPU.Runtime.Bus
import SigabaNeoStd.GPU.PTX.Block.Stride

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-! A lane covers a stripe up to the next CTA barrier. Two successive
stripes can belong to different rows. Their private cells are disjoint,
so the end of scaling and the next copy need no additional barrier. -/
variable {T : Type} {P : Machine T} {t : T} {M N A : Mem} {s z u : Thread}
  {W U : Loc → Prop} {n k : ℕ}

def access (W : Loc → Prop) (l : Loc) := ro 1 l ∨ W l
def union (W U : Loc → Prop) (l : Loc) := W l ∨ U l

def Pass (P : Machine T) (t : T) (W : Loc → Prop) (M : Mem) (s : Thread)
    (N : Mem) (z : Thread) :=
  ∀ f, Live f s → ∃ g, Lane P t (access W) M N f g W ∧ Live g z

theorem report (h : Through P t (access W) W M s A z)
    (agree : ∀ l, W l → A l = N l) : Pass P t W M s N z := by
  intro f live
  obtain ⟨g,go,hg⟩ := h _ live
  exact ⟨_,Spec.change (go.toLane (fun _ => Or.inr)) (.refl _) ⟨fun _ _ => rfl,agree⟩,hg⟩

theorem idlePass (agree : ∀ l, W l → M l = N l) : Pass P t W M s N s :=
  report (fun f live => ⟨f,Segment.refl,live⟩) agree

theorem beforePass (p : Through P t (ro 1) blank M s M u) (q : Pass P t W M u N z) :
    Pass P t W M s N z := by
  intro f live
  obtain ⟨a,b,ok⟩ := p f live
  obtain ⟨c,d,e⟩ := q a ok
  have h : Lane P t (access W) M N f a blank :=
    Spec.change ((b.toLane (fun _ v => v.elim)).read (fun _ => Or.inl)) (.refl _)
      ⟨fun _ _ => rfl,fun _ v => v.elim⟩
  exact ⟨c,h.before d,e⟩

theorem Pass.after (p : Pass P t W M s N u) (q : Through P t blank blank M u M z) :
    Pass P t W M s N z := by
  intro f live
  obtain ⟨a,b,ok⟩ := p f live
  obtain ⟨c,d,e⟩ := q a ok
  have h : Lane P t blank M N a c blank :=
    Spec.change (d.toLane (fun _ => id)) (.refl _) ⟨fun _ _ => rfl,fun _ v => v.elim⟩
  exact ⟨c,b.pureEnd h,e⟩

theorem Pass.pair (p : Pass P t W M s N u) (q : Pass P t U M u N z)
    (safe : ∀ l, W l → ¬access U l) : Pass P t (union W U) M s N z := by
  intro f live
  obtain ⟨a,b,ok⟩ := p f live
  obtain ⟨c,d,e⟩ := q a ok
  have r : Lane P t (access (union W U)) M N f a W :=
    b.read (fun _ h => h.imp id Or.inl)
  exact ⟨c,r.follow d (fun _ h => h.imp id Or.inr) safe,e⟩

theorem repeatPass {w : ℕ → Loc → Prop}
    (disj : Stride.Independent n (ro 1) w w) (head : ℕ → Thread) (endAt : Thread)
    (step : ∀ i, i < n → Pass P t (w i) M (head i) N (head (i+256)))
    (done : ∀ i, n ≤ i → head i = endAt) :
    Pass P t (Stride.stripe w n 256 k) M (head k) N endAt := by
  intro f live
  exact disj.loop (M:=M) (N:=N) (t:=t) (by decide : 0 < 256)
    (fun i x => Live x (head i)) (fun x => Live x endAt)
    (fun i hi => step i hi) (fun i h _ l => by rwa [← done i h]) live

theorem unionStripe (w u : ℕ → Loc → Prop) (n k : ℕ) :
    union (Stride.stripe w n 256 k) (Stride.stripe u n 256 k) =
      Stride.stripe (fun i => union (w i) (u i)) n 256 k := by
  funext l
  apply propext
  constructor
  · rintro (⟨i,h,a⟩|⟨i,h,b⟩)
    · exact ⟨i,h,.inl a⟩
    · exact ⟨i,h,.inr b⟩
  · rintro ⟨i,h,a|b⟩
    · exact .inl ⟨i,h,a⟩
    · exact .inr ⟨i,h,b⟩

end SigabaNeo.Lattices.GPU.Runtime.Ntt
