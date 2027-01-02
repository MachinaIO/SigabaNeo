import SigabaNeoStd.GPU.PTX.Block.Group
import SigabaNeoStd.GPU.PTX.Block.Lift

/-! # Alternating CTA and warp barriers at a runtime block size -/

namespace PtxSym.Block.Flexible
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

abbrev Lanes (n m : ℕ) := Fin n × Fin m
abbrev Warp (m : ℕ) := Fin ((m+31)/32)

variable {n m : ℕ} {P : Machine (Lanes n m)} {c : Fin n} {w : Warp m}
  {R W : Loc → Prop} {x y : State (Lanes n m)} {sc : Scope}

def idOf (i : Fin m) : Warp m := ⟨i.val/32,by omega⟩
def block (c : Fin n) (t : Lanes n m) := t.1 = c
def warp (c : Fin n) (w : Warp m) (t : Lanes n m) := t.1 = c ∧ idOf t.2 = w

structure Shape (P : Machine (Lanes n m)) : Prop where
  pos : 0 < m
  cta : ∀ t, P.cta t = t.1.val
  tid : ∀ t, (P.env t).tid = t.2.val

def At (P : Machine (Lanes n m)) (c : Fin n) (y : State (Lanes n m)) (sc : Scope) :=
  ∀ i, (y.thread (c,i)).fault = false ∧ reached (P.env (c,i)) (y.thread (c,i)) sc

def Whole (m : ℕ) (sc : Scope) := sc = .cta ∨ (sc = .warp ∧ m ≤ 32)

theorem At.ready (h : At P c y sc) {t : Lanes n m} (ht : t.1 = c) :
    (y.thread t).fault = false ∧ reached (P.env t) (y.thread t) sc := by
  subst c
  exact h _

theorem At.waiting (h : At P c y sc) (t : Lanes n m) (ht : t.1 = c) :
    Waiting P 0 t (y.thread t) :=
  .inr ⟨sc,by cases sc <;> simp [level],(h.ready ht).2⟩

theorem At.ctaWait (h : At P c y .cta) (t : Lanes n m) (ht : t.1 = c) :
    Waiting P 1 t (y.thread t) := .inr ⟨.cta,by decide,(h.ready ht).2⟩

theorem Shape.whole (d : Shape P) (full : Whole m sc) {t : Lanes n m} (ht : t.1 = c)
    (u : Lanes n m) : part P sc t u ↔ u.1 = c := by
  rcases full with rfl|⟨rfl,hm⟩
  · simp [part,d.cta,ht,Fin.val_inj]
  · simp [part,Scope.width,d.cta,d.tid,ht,Fin.val_inj,show t.2.val/32 = 0 by omega,
      show u.2.val/32 = 0 by omega]

theorem Shape.inWarp (d : Shape P) {t : Lanes n m} (ht : warp c w t) (u : Lanes n m) :
    part P .warp t u ↔ warp c w u := by
  obtain ⟨h,rfl⟩ := ht
  simp [part,Scope.width,d.cta,d.tid,warp,h,Fin.val_inj,idOf]

theorem Shape.release (d : Shape P) (full : Whole m sc) (h : Spec P (block c) 2 R W x y)
    (a : At P c y sc) : Spec P (block c) 2 R W x (advance y) := by
  refine h.sync sc (full.symm.imp_left And.left) ⟨(c,⟨0,d.pos⟩),rfl⟩
    (fun _ ht => d.whole full ht) ?_ (fun _ ht => a.ready ht)
  rcases full with rfl|⟨rfl,_⟩ <;> decide

theorem Shape.releaseWarp (d : Shape P) (h : Spec P (warp c w) 1 R W x y)
    (a : At P c y .warp) : Spec P (warp c w) 1 R W x (advance y) := by
  refine h.sync .warp (.inl rfl) ⟨(c,⟨32*w.val,by omega⟩),rfl,?_⟩
    (fun _ ht => d.inWarp ht) (by decide) (fun _ ht => a.ready ht.1)
  apply Fin.ext
  change 32*w.val/32 = _
  omega

/-- Distinct lanes may update their inputs in place. -/
theorem independent {g : Lanes n m → Prop} (rd wr : Fin m → Loc → Prop)
    (sub : ∀ t, g t → t.1 = c)
    (inputs : ∀ t, g t → ∀ l, rd t.2 l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, g t ∧ wr t.2 l)
    (free : ∀ i j l, wr i l → rd j l ∨ wr j l → i = j)
    (run : ∀ i, Lane P (c,i) (rd i) x.mem y.mem (x.thread (c,i)) (y.thread (c,i)) (wr i))
    (idle : ∀ t, t.1 = c → Waiting P 0 t (y.thread t)) :
    Spec P g 0 R W x y := by
  classical
  let I := {t : Lanes n m // g t}
  have parts : Partition g R W (fun (i : I) t => t = i.val)
      (fun i => rd i.val.2) (fun i => wr i.val.2) :=
    ⟨fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩, by rintro ⟨i,rfl⟩;exact i.property⟩,
     fun _ _ _ a b => Subtype.ext (a.symm.trans b),
     fun i => inputs _ i.property,
     fun l => by rw [outputs];exact ⟨fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩,
       fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩⟩,
     fun i j l a b => Subtype.ext (Prod.ext ((sub _ i.property).trans (sub _ j.property).symm)
       (free _ _ l a b))⟩
  refine Spec.parallel parts ?_ (fun t ht => idle t (sub t ht))
  intro i
  have e := sub _ i.property
  subst c
  exact (run i.val.2).toSpec rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem Shape.raiseBlock (d : Shape P) (full : Whole m sc) (a : At P c y sc)
    (run : Spec P (block c) 0 R W x y) : Spec P (block c) 2 R W x y := by
  apply run.liftFinal 2
  intro t s ht _ hs u hu
  obtain rfl := hs.unique (a.ready ht).2
  exact (d.whole full ht u).mpr hu

theorem Shape.raiseWarp (d : Shape P) (simple : sc = .warp ∨ sc = .cta) (a : At P c y sc)
    (run : Spec P (warp c w) 0 R W x y) : Spec P (warp c w) 1 R W x y := by
  apply run.liftFinal 1
  intro t s ht le hs u hu
  obtain rfl := hs.unique (a.ready ht.1).2
  rcases simple with rfl|rfl
  · exact (d.inWarp ht u).mpr hu
  · exact False.elim (by revert le;decide)

theorem Shape.join (d : Shape P) (rd wr : Warp m → Loc → Prop)
    (inputs : ∀ i l, rd i l → R l)
    (outputs : ∀ l, W l ↔ ∃ i, wr i l)
    (free : ∀ i j l, wr i l → rd j l ∨ wr j l → i = j)
    (run : ∀ i, Spec P (warp c i) 1 (rd i) (wr i) x y)
    (a : At P c y .cta) : Spec P (block c) 2 R W x y := by
  have parts : Partition (block c) R W (warp c) rd wr :=
    ⟨fun t => ⟨fun h => ⟨idOf t.2,h,rfl⟩, fun ⟨_,h⟩ => h.1⟩,
     fun _ _ _ h k => h.2.symm.trans k.2, inputs,outputs,free⟩
  refine (Spec.parallel parts run a.ctaWait).liftLast (by decide) ?_
  intro t sc ht _ _ hs u hu
  obtain rfl := hs.unique (a.ready ht).2
  exact (d.whole (.inl rfl) ht u).mpr hu

end PtxSym.Block.Flexible
