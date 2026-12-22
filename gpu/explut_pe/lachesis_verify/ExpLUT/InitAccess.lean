import ExpLUT.InitABI

/-! Global word operations against sparse launch memory. Each load is
specified by its eight resident bytes, each store publishes both the
stored and initialized snapshots. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 450000
set_option maxRecDepth 14000

structure Lane where
  a : Mode
  p : Args
  body : Code
  h : Heap
  out : List PEArray
  i : Nat

def Lane.w (l : Lane) := l.a.world l.p l.body l.h l.out l.i
def Lane.addr (l : Lane) (m : Bytes) (x : Nat) (v : Nat) :=
  ∀ j < 8, snapshot l.h m (x+j) = some (byteOf v j)
def Lane.readable (l : Lane) (x : Nat) :=
  ∀ y, x ≤ y → y < x+8 → Dense.readsByte l.out l.a.n l.i y = true
def Lane.writable (l : Lane) (x : Nat) :=
  ∀ y, x ≤ y → y < x+8 → Dense.ownsByte l.out l.a.n l.i y = true

variable {l : Lane} {m : Bytes} {r : RF} {base off ptr d x v : Nat}

theorem locate (l : Lane) (m : Bytes) {k : Nat} (room : CoveredBytes l.h x k)
    (pos : 0 < k) (al : x % k = 0) :
    (l.w m).e.elems (.sp .global) k 1 x = some [span l.h x k] := by
  apply replay_span _ room pos al
  intro a b
  change ((l.a.batch l.p l.body 0).launch l.h).allocLoc a b = _
  simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]

theorem disp {w : World} {f : Replay.Frame} (addr : regs w f ptr = some base)
    (eq : base+off = x) (fit : x < B) :
    (f.view w.e).val w.e (.disp ptr 64 off) = some x := by
  unfold regs at addr
  simp [TState.val,addr,ofInt]
  unfold B at fit
  omega

theorem ld (addr : r ptr = some base) (eq : base+off = x)
    (fit : x < B) (al : x % 8 = 0) (read : l.readable x)
    (small : v < B) (input : l.addr m x v) :
    Cycle (l.w m) r (none,.ld .weak (.sp .global) 8 [d] (.disp ptr 64 off)) (put r d v) := by
  let w := l.w m
  obtain ⟨cov,bytes⟩ := replay_read_span (l.a.batch l.p l.body 0) (k := 8) small input
  change readLE w.init w.m (span l.h x 8) = _ at bytes
  have loc := locate l m cov (by decide) al
  have ok : w.allow (.acc ⟨span l.h x 8,.read .weak .ret (.num v)⟩) = true := by
    let check := fun k j => Dense.readsByte l.out l.a.n l.i (absAddr l.h k j)
    have all : (span l.h x 8).all (Dense.checkByte l.h 32 l.i check) = true :=
      replay_span_check cov (fun _ _ => read _)
    change (span l.h x 8).all (Dense.checkLoad l.h 32 l.i check) = true
    exact List.all_eq_true.mpr fun b hb =>
      by simp [Dense.checkLoad,List.all_eq_true.mp all b hb]
  intro f rf fetch
  refine ⟨(f.set d v).adv,?_,rfl,?_⟩
  · change regs (l.w m) (f.set d v) = _
    rw [setRF,rf]
  intro n
  have val := disp (w := w) (f := f) ((congrFun rf ptr).trans addr) eq fit
  change run w _ f = run w _ _
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .global) 8 [d] (.disp ptr 64 off)) = some q ∧
      q.out = ⟨[[.acc ⟨span l.h x 8,.read .weak .ret (.num v)⟩]],[]⟩ ∧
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
      next ls h =>
        have hl := Option.some.inj (h.symm.trans loc)
        subst ls
        have rem : v % 18446744073709551616 = v := Nat.mod_eq_of_lt small
        simp [bytes,Loaded,rem,Replay.Frame.load]
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,bytes,done]

private theorem storeOne {w : World} {f : Replay.Frame} {ls₀ : List Loc} {n : Nat}
    (val : (f.view w.e).val w.e (.disp ptr 64 off) = some x)
    (loc : w.e.elems (.sp .global) 8 1 x = some [ls₀])
    (src : regs w f d = some v) (small : v < B)
    (fetch : w.e.code[f.pc]? = some (none,.st .weak (.sp .global) 8 (.disp ptr 64 off) [.reg d]))
    (ok : w.allow (.acc ⟨ls₀,.write .weak v⟩) = true) :
    run w (n+1) f = run {w with m := writeLE w.m ls₀ v} n f.adv := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.st .weak (.sp .global) 8 (.disp ptr 64 off) [.reg d]) = some q ∧
      q.out = ⟨[[.acc ⟨ls₀,.write .weak v⟩]],[]⟩ ∧ q.next = f.adv := by
    rw [Replay.issue]
    have data : [Src.reg d].mapM (TState.val w.e (f.view w.e)) = some [v] := by
      change (f.view w.e).regs d = some v at src
      simp [TState.val,src]
    have rem : v % 18446744073709551616 = v := Nat.mod_eq_of_lt small
    split
    · grind only
    next p h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst p
      simp only [List.length_cons,List.length_nil]
      split
      next ls vs hl hv =>
        have el := Option.some.inj (hl.symm.trans loc)
        have ev := Option.some.inj (hv.symm.trans data)
        subst ls vs
        simp [rem]
      · grind only
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,done]

theorem rebase (l : Lane) (m u : Bytes) : {(l.w m) with m := u} = l.w u := rfl

theorem st {f : Replay.Frame} (addr : regs (l.w m) f ptr = some base)
    (eq : base+off = x) (fit : x < B) (al : x % 8 = 0) (write : l.writable x)
    (covered : CoveredBytes l.h x 8) (fr : Fresh m)
    (src : regs (l.w m) f d = some v) (small : v < B)
    (fetch : l.body[f.pc]? = some (none,.st .weak (.sp .global) 8 (.disp ptr 64 off) [.reg d])) :
    ∃ u, Fresh u ∧ stored l.h u = storeAt (stored l.h m) x 8 v ∧
      snapshot l.h u = storeAt (snapshot l.h m) x 8 v ∧
      ∀ n, run (l.w m) (n+1) f = run (l.w u) n f.adv := by
  let w := l.w m
  have loc := locate l m covered (by decide) al
  have ok : w.allow (.acc ⟨span l.h x 8,.write .weak v⟩) = true := by
    change (span l.h x 8).all (Dense.checkByte l.h 32 l.i (fun k j => Dense.ownsByte l.out l.a.n l.i (absAddr l.h k j))) = true
    exact replay_span_check (d := 32) (i := l.i)
      (allow := fun k j => Dense.ownsByte l.out l.a.n l.i (absAddr l.h k j)) covered
      (fun k j => write (absAddr l.h k j))
  have val := disp (w := l.w m) (f := f) addr eq fit
  obtain ⟨fresh,storedEq,snapEq⟩ := replay_write_span covered fr v
  refine ⟨writeLE m (span l.h x 8) v,fresh,storedEq,snapEq,fun n => ?_⟩
  have he : w.e.code = l.body := rfl
  rw [← he] at fetch
  have hh := storeOne (w := w) (f := f) (ptr := ptr) (d := d) (n := n) (off := off) (v := v) (x := x) (ls₀ := span l.h x 8) val loc src small fetch ok
  rw [rebase] at hh
  exact hh

end ExpLUT.InitPTX
