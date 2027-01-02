import SigabaNeoStd.GPU.PTX.Block.Group
import SigabaNeoStd.GPU.PTX.Block.Lift

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Factor a 256-thread CTA through its eight physical warps. This
does not serialize lanes within a warp. Each level proves disjointness
of a writer's locations from every other participant's reads and writes. -/

abbrev Threads (n : ℕ) := Fin n × Fin 256
variable {n : ℕ} {P : Machine (Threads n)} {c : Fin n} {w : Fin 8}
  {R W S U : Loc → Prop} {x y z : State (Threads n)}

def blockOf (c : Fin n) (t : Threads n) := t.1 = c
def warpOf (c : Fin n) (w : Fin 8) (t : Threads n) := t.1 = c ∧ t.2.val / 32 = w.val
def warpId (i : Fin 256) : Fin 8 := ⟨i.val / 32,by omega⟩

structure Geometry (P : Machine (Threads n)) : Prop where
  cta : ∀ t, P.cta t = t.1.val
  tid : ∀ t, (P.env t).tid = t.2.val

theorem Geometry.blockMember (d : Geometry P) {t : Threads n} (h : blockOf c t)
    (u : Threads n) : part P .cta t u ↔ blockOf c u := by
  simp [part,d.cta,blockOf,show t.1 = c from h, Fin.val_inj]

theorem Geometry.warpMember (d : Geometry P) {t : Threads n} (h : warpOf c w t)
    (u : Threads n) : part P .warp t u ↔ warpOf c w u := by
  simp [part,Scope.width,d.cta,d.tid,warpOf,h.1,h.2,Fin.val_inj]

theorem Geometry.exchangeMember (d : Geometry P) {t : Threads n} (h : warpOf c w t)
    (u : Threads n) : part P (.exchange .warp) t u ↔ warpOf c w u := by
  simpa only [part,Scope.width,reduceCtorEq,false_or] using d.warpMember h u

theorem Spec.blockSync (h : Spec P (blockOf c) 2 R W x y) (d : Geometry P)
    (ready : ∀ t, blockOf c t → (y.thread t).fault = false ∧ reached (P.env t) (y.thread t) .cta) :
    Spec P (blockOf c) 2 R W x (advance y) :=
  h.sync .cta (by decide) ⟨(c,0),rfl⟩ (fun _ ht => d.blockMember ht) (by decide) ready

theorem Spec.warpSync (h : Spec P (warpOf c w) 1 R W x y) (d : Geometry P)
    (ready : ∀ t, warpOf c w t → (y.thread t).fault = false ∧ reached (P.env t) (y.thread t) .warp) :
    Spec P (warpOf c w) 1 R W x (advance y) :=
  h.sync .warp (by decide) ⟨(c,⟨32*w.val,by omega⟩),rfl,by change 32*w.val/32 = _;omega⟩
    (fun _ ht => d.warpMember ht) (by decide) ready

theorem Spec.overwrite {g : Threads n → Prop} {r : ℕ}
    (h : Spec P g r R W x y) (k : Spec P g r R W y z)
    (fixed : ∀ l, R l → ¬W l → x.mem l = y.mem l) :
    Spec P g r R W x z := by
  simpa only [or_self] using h.seq k fixed (fun _ a b => (b a).elim)

/-- A warp can finish an independent interval at a barrier or a
full-warp exchange. An octet exchange may resume before the other
three octets and must be handled in its own group. -/
def WarpWaiting (P : Machine (Threads n)) (t : Threads n) (s : Thread) :=
  s.pc = (P.env t).code.length ∨
    ∃ sc, sc ≠ .exchange .octet ∧ reached (P.env t) s sc

theorem warpLanes (d : Geometry P) (rd wr : Threads n → Loc → Prop)
    (inputs : ∀ t, warpOf c w t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, warpOf c w t ∧ wr t l)
    (free : ∀ t u, warpOf c w t → warpOf c w u →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, warpOf c w t → Lane P t (rd t) x.mem y.mem (x.thread t) (y.thread t) (wr t))
    (idle : ∀ t, warpOf c w t → WarpWaiting P t (y.thread t)) :
    Spec P (warpOf c w) 1 R W x y := by
  classical
  let I := {t : Threads n // warpOf c w t}
  have parts : Partition (warpOf c w) R W (fun (i : I) t => t = i.val)
      (fun i => rd i.val) (fun i => wr i.val) :=
    ⟨fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩, by rintro ⟨i,rfl⟩;exact i.property⟩,
     fun _ _ _ a b => Subtype.ext (a.symm.trans b),
     fun i => inputs _ i.property,
     fun l => by rw [outputs];exact ⟨fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩,
       fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩⟩,
     fun i j l a b => Subtype.ext (free _ _ i.property j.property l a b)⟩
  have wait : ∀ t, warpOf c w t → Waiting P 0 t (y.thread t) := by
    intro t ht
    rcases idle t ht with h | ⟨a,_,r⟩
    · exact .inl h
    · exact .inr ⟨a,by cases a <;> simp [level],r⟩
  have run := Spec.parallel parts (fun i => (go _ i.property).toSpec rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)) wait
  apply run.liftFinal 1
  intro t sc ht le hs u hu
  cases sc with
  | cta => exact False.elim (by revert le;decide)
  | warp => exact (d.warpMember ht u).mpr hu
  | exchange span =>
    cases span with
    | warp => exact (d.exchangeMember ht u).mpr hu
    | octet =>
      rcases idle t ht with halt | ⟨a,ha,r⟩
      · simp [reached,List.getElem?_eq_none halt.ge] at hs
      · exact (ha (r.unique hs)).elim

theorem blockWarps (d : Geometry P) (rd wr : Fin 8 → Loc → Prop)
    (inputs : ∀ i l, rd i l → R l)
    (outputs : ∀ l, W l ↔ ∃ i, wr i l)
    (free : ∀ i j l, wr i l → rd j l ∨ wr j l → i = j)
    (go : ∀ i, Spec P (warpOf c i) 1 (rd i) (wr i) x y)
    (idle : ∀ t, blockOf c t → Waiting P 1 t (y.thread t)) :
    Spec P (blockOf c) 2 R W x y := by
  have parts : Partition (blockOf c) R W (warpOf c) rd wr :=
    ⟨fun t => ⟨fun h => ⟨warpId t.2,h,rfl⟩, fun ⟨_,h⟩ => h.1⟩,
     fun _ _ _ a b => Fin.ext (a.2.symm.trans b.2), inputs,outputs,free⟩
  apply (Spec.parallel parts go idle).lift (by decide)
  intro t sc ht le _ _ _ u hu
  cases sc with
  | cta => exact (d.blockMember ht u).mpr hu
  | warp | exchange _ => simp [level] at le

theorem blockLanes (d : Geometry P) (rd wr : Threads n → Loc → Prop)
    (inputs : ∀ t, blockOf c t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, blockOf c t ∧ wr t l)
    (free : ∀ t u, blockOf c t → blockOf c u → ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, blockOf c t → Lane P t (rd t) x.mem y.mem (x.thread t) (y.thread t) (wr t))
    (idle : ∀ t, blockOf c t → Waiting P 1 t (y.thread t)) :
    Spec P (blockOf c) 2 R W x y := by
  let family := fun (reg : Threads n → Loc → Prop) (w : Fin 8) (l : Loc) =>
    ∃ t, warpOf c w t ∧ reg t l
  refine blockWarps d (family rd) (family wr)
    (fun _ l ⟨t,ht,h⟩ => inputs t ht.1 l h) ?_ ?_ ?_ idle
  · intro l
    rw [outputs]
    exact ⟨fun ⟨t,h,b⟩ => ⟨warpId t.2,t,⟨h,rfl⟩,b⟩,fun ⟨_,t,h,b⟩ => ⟨t,h.1,b⟩⟩
  · rintro i j l ⟨t,ht,a⟩ (⟨u,hu,b⟩|⟨u,hu,b⟩)
    · obtain rfl := free t u ht.1 hu.1 l a (.inl b)
      exact Fin.ext (ht.2.symm.trans hu.2)
    · obtain rfl := free t u ht.1 hu.1 l a (.inr b)
      exact Fin.ext (ht.2.symm.trans hu.2)
  · intro i
    refine warpLanes d rd wr (fun t ht _ h => ⟨t,ht,h⟩) (fun _ => Iff.rfl)
      (fun t u ht hu => free t u ht.1 hu.1) (fun t ht => go t ht.1) ?_
    intro t ht
    rcases idle t ht.1 with h|⟨sc,hl,hs⟩
    · exact .inl h
    · exact .inr ⟨sc,by rintro rfl;exact (lt_irrefl 1) hl,hs⟩

end PtxSym.Block
