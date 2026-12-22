import ExpLUT.InitStores

/-! Word and paired subword loads at actual global and local addresses. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}

variable {w : World} {r : RF}
theorem globalScalar {d a k ptr base delta : Nat}
    (addr : r ptr = some base) (eq : base+delta = a) (fit : a < B)
    {l0 : List Loc} {x0 : Nat}
    (loc : w.e.elems (.sp .global) k 1 a = some [l0])
    (p0 : Param w k x0 l0) :
    Cycle w r (none,.ld .weak (.sp .global) k [d] (.disp ptr 64 delta)) (put r (d) x0) := by
  intro f rf fetch
  refine ⟨(f.set (d) x0).adv,?_,rfl,?_⟩
  · change regs w (f.set (d) x0) = _
    simp only [setRF,rf]
  intro n
  have val := disp (w := w) (f := f) ((congrFun rf ptr).trans addr) eq fit
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (ls : List Loc) (y : Nat) : Ev Loc := .acc ⟨ls,.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .global) k [d] (.disp ptr 64 delta)) = some q ∧
      q.out = ⟨[[ev l0 x0]],[]⟩ ∧ q.next = (f.set (d) x0).adv := by
    rw [Replay.issue]
    split
    · grind
    next u h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst u
      simp only [List.length_cons,List.length_nil]
      split
      · grind
      next ls eq =>
        have h : ls = [l0] := Option.some.inj (eq.symm.trans loc)
        subst ls
        simp [p0.2.1,Nat.mod_eq_of_lt p0.1,Loaded,ev,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,p0.2.2,p0.2.1,publish,event,done]

theorem globalPair {d a k ptr base delta : Nat}
    (addr : r ptr = some base) (eq : base+delta = a) (fit : a < B)
    {l0 l1 : List Loc} {x0 x1 : Nat}
    (loc : w.e.elems (.sp .global) k 2 a = some [l0,l1])
    (p0 : Param w k x0 l0) (p1 : Param w k x1 l1) :
    Cycle w r (none,.ld .weak (.sp .global) k [d,e] (.disp ptr 64 delta)) (put (put r (d) x0) (e) x1) := by
  intro f rf fetch
  refine ⟨((f.set (d) x0).set (e) x1).adv,?_,rfl,?_⟩
  · change regs w ((f.set (d) x0).set (e) x1) = _
    simp only [setRF,rf]
  intro n
  have val := disp (w := w) (f := f) ((congrFun rf ptr).trans addr) eq fit
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (ls : List Loc) (y : Nat) : Ev Loc := .acc ⟨ls,.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .global) k [d,e] (.disp ptr 64 delta)) = some q ∧
      q.out = ⟨[[ev l0 x0,ev l1 x1]],[]⟩ ∧ q.next = ((f.set (d) x0).set (e) x1).adv := by
    rw [Replay.issue]
    split
    · grind
    next u h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst u
      simp only [List.length_cons,List.length_nil]
      split
      · grind
      next ls eq =>
        have h : ls = [l0,l1] := Option.some.inj (eq.symm.trans loc)
        subst ls
        simp [p0.2.1,Nat.mod_eq_of_lt p0.1,p1.2.1,Nat.mod_eq_of_lt p1.1,Loaded,ev,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,p0.2.2,p0.2.1,p1.2.2,p1.2.1,publish,event,done]

theorem privateLoad {base off ptr x v : Nat} {w : World} {ls : List Loc}
    (addr : r ptr = some base) (eq : base+off = x) (fit : x < B)
    (loc : w.e.elems (.sp .local) 8 1 x = some [ls])
    (bytes : readLE w.init w.m ls = some v)
    (ok : w.allow (.acc ⟨ls,.read .weak .ret (.num v)⟩) = true) (small : v < B) :
    Cycle w r (none,.ld .weak (.sp .local) 8 [d] (.disp ptr 64 off)) (put r d v) := by
  intro f rf fetch
  refine ⟨(f.set d v).adv,?_,rfl,?_⟩
  · change regs w (f.set d v) = _
    rw [setRF,rf]
  intro n
  have val := disp (w := w) (f := f) ((congrFun rf ptr).trans addr) eq fit
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .local) 8 [d] (.disp ptr 64 off)) = some q ∧
      q.out = ⟨[[.acc ⟨ls,.read .weak .ret (.num v)⟩]],[]⟩ ∧
      q.next = (f.set d v).adv := by
    rw [Replay.issue]
    split
    · grind
    next p h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst p
      simp only [List.length_cons,List.length_nil]
      split
      · grind
      next u h =>
        have hl := Option.some.inj (h.symm.trans loc)
        subst u
        have rem : v % 18446744073709551616 = v := Nat.mod_eq_of_lt small
        simp [bytes,Loaded,rem,Replay.Frame.load]
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,bytes,done]


theorem Link.privateRead (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.ld .weak (.sp .local) 8 [d] (.disp p 64 off)))
    (ok : loadStep c s p off d = some z) : Progress l c m₀ x m f z := by
  unfold loadStep at ok
  split at ok
  next v place =>
    split at ok
    next good =>
      cases ok
      obtain ⟨al,room,nn,w,hw,eq⟩ := h.offset place
      obtain ⟨small,bytes⟩ := h.scratch v al good
      rw [← Int.toNat_of_nonneg nn] at fetch
      refine h.cycle (privateLoad hw eq (by have := Local.bound l.a;omega)
        (Local.word l m room al) ?_ (Local.accept l m _ _).1 small) fetch trivial rfl
      apply replay_read_bytes (k := 8) small
      rw [Lane.chunk,List.map_map]
      apply List.map_congr_left
      intro k hk
      change getByte _ m _ = _
      simp [getByte,bytes k (List.mem_range.mp hk)]
    contradiction
  contradiction

theorem Link.fetchWord (h : Link l c m₀ s x m f) {b : Bank} {u : Nat}
    (place : addr c s p off = some (b,u)) (read : c.canRead b u) (d : Nat) :
    Cycle (l.w m) x.r (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off))
      (put x.r d (x.words b u)) := by
  obtain ⟨valid,nn,w,hw,eq⟩ := h.place place
  obtain ⟨al,lim⟩ := h.region.span b u valid
  rw [← Int.toNat_of_nonneg nn]
  exact ld hw eq (by omega) al (h.region.read _ _ valid (Bool.and_eq_true_iff.mp read).1)
    (h.valued _ _ valid).1 (h.resident.full valid read)

theorem Link.read (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off)))
    (ok : readStep c s p off d = some z) : Progress l c m₀ x m f z := by
  unfold readStep at ok
  split at ok
  next b u place =>
    split at ok
    next good =>
      cases ok
      exact h.cycle (h.fetchWord place good d) fetch (h.valued _ _ (h.place place).1).2.1 rfl
    contradiction
  contradiction

end Verify
end ExpLUT.InitPTX
