import ExpLUT.InitStores

/-! Preservation of live private slots, program data and the two replay
views by all three permitted forms of store. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 360000
set_option maxRecDepth 14000

namespace Verify

variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}


theorem Link.save (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.st .weak (.sp .local) 8 (.disp p 64 off) [.reg d]))
    (ok : saveStep c s p off d none = some z) : Progress l c m₀ x m f z := by
  unfold saveStep at ok
  split at ok
  next v place =>
    dsimp only at ok
    split at ok
    next good =>
      cases ok
      have hd := h.useReg (d := d) (by simpa using good)
      obtain ⟨al,room,nn,w,hw,eq⟩ := h.offset place
      have val := disp (w := l.w m) (f := f) ((congrFun h.regs_eq p).trans hw) eq
        (by have := Local.bound l.a;omega)
      obtain ⟨same,bytes⟩ := Local.push l (a := v) (k := 8) h.fresh (x.reg d%B)
      refine ⟨f.adv,_,1,le_rfl,h.push same al (Nat.mod_lt _ (by decide : 0 < B)) bytes,?_⟩
      intro n
      exact rawWrite val (Local.word l m room al) hd
        (by rw [h.pc,Int.toNat_of_nonneg nn];exact fetch) (Local.accept l m _ _).2
    contradiction
  contradiction

theorem Link.savePair (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.st .weak (.sp .local) 4 (.disp p 64 off) [.reg d,.reg e]))
    (ok : saveStep c s p off d (some e) = some z) : Progress l c m₀ x m f z := by
  unfold saveStep at ok
  split at ok
  next v place =>
    dsimp only at ok
    split at ok
    next good =>
      cases ok
      rw [Bool.and_eq_true] at good
      have hd := h.useReg good.1
      have he := h.useReg (d := e) good.2
      obtain ⟨al,room,nn,w,hw,eq⟩ := h.offset place
      have val := disp (w := l.w m) (f := f) ((congrFun h.regs_eq p).trans hw) eq
        (by have := Local.bound l.a;omega)
      let lo := x.reg d%4294967296
      let hi := x.reg e%4294967296
      obtain ⟨a,low⟩ := Local.push l (a := v) (k := 4) h.fresh lo
      obtain ⟨b,high⟩ := Local.push l (a := v+4) (k := 4) a.fresh hi
      refine ⟨f.adv,_,1,le_rfl,h.push (a.trans b) al (pack32_lt (x.reg d) (x.reg e)) ?_,?_⟩
      · intro t
        rw [high,low]
        split
        next ht =>
          rw [ite_eq_left (by omega),show t-v = 4+(t-(v+4)) by omega,pack32_hi _ _ (by omega)]
        next ht =>
          split
          next lt => rw [ite_eq_left (by omega),pack32_low _ _ (by omega)]
          rw [ite_eq_right (by omega)]
      · intro n
        exact rawPair val (pairRoom room al m) hd he
          (by rw [h.pc,Int.toNat_of_nonneg nn];exact fetch) (acceptHalf ..) (acceptHalf ..)
    contradiction
  contradiction

theorem preserved {u v : Nat} (l : Lane) (m : Bytes) (a : Nat) :
    (writeLE m (span l.h a u) v)[l.byte d]? = m[l.byte d]? := by
  have aux : ∀ (ls : List Loc), l.byte d ∉ ls → ∀ (t : Bytes) w,
      (writeLE t ls w)[l.byte d]? = t[l.byte d]? := by
    intro ls
    induction ls with
    | nil => intros; rfl
    | cons q qs ih =>
      intro ne t w
      simp only [List.mem_cons,not_or] at ne
      rw [writeLE,ih ne.2]
      simp [Std.HashMap.getElem?_insert,Ne.symm ne.1]
  apply aux
  intro mem
  obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
  unfold cell at eq
  cases hq : location l.h (a+j) with
  | none => simp [hq,Lane.byte] at eq
  | some q =>
    obtain ⟨_,_,_,rfl,_⟩ := replay_location hq
    simp [hq,Lane.byte] at eq

theorem adv_eq (l : Lane) (m u : Bytes) (f : Replay.Frame) :
    regs (l.w u) f.adv = regs (l.w m) f := rfl

theorem Link.write (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.st .weak (.sp .global) 8 (.disp p 64 off) [.reg d]))
    (ok : writeStep c s p off d = some z) : Progress l c m₀ x m f z := by
  unfold writeStep at ok
  split at ok
  next b u place =>
    split at ok
    next good =>
      cases ok
      rw [Bool.and_eq_true] at good
      have hd := h.useReg good.2
      obtain ⟨valid,nn,w,hw,eq⟩ := h.place place
      let a := b.base l.p + u
      obtain ⟨al,lim⟩ := h.region.span b u valid
      obtain ⟨write,room⟩ := h.region.write b u valid good.1
      have val := disp (w := l.w m) (f := f) ((congrFun h.regs_eq p).trans hw) eq (by omega)
      have loc := locate l m room (by decide) al
      let t := x.reg d%B
      have small : t < B := Nat.mod_lt _ (by decide)
      obtain ⟨fresh,st,sn⟩ := replay_write_span room h.fresh t
      refine ⟨f.adv,writeLE m (span l.h a 8) t,1,le_rfl,?_,?_⟩
      · change Link l c m₀ {s with pc := s.pc+1} (x.write b u t) _ _
        refine ⟨h.region,fresh,h.valued.patch good.1 small,h.resident.patch h.region valid sn,
          ?_,congrArg (·+1) h.pc,?_,h.types,?_,?_,?_⟩
        · intro j hj live
          obtain ⟨bound,old⟩ := h.scratch j hj live
          refine ⟨bound,fun k hk => ?_⟩
          rw [preserved]; exact old k hk
        · rw [adv_eq l m,h.regs_eq]; rfl
        · simp only [Data.write,render,st,h.stored_eq,a]
        · simp only [Data.write,render,sn,h.snapshot_eq,a]
        · intro b' u' v' mem
          rcases List.mem_cons.mp mem with e|e
          · cases e; exact ⟨valid,good.1,small⟩
          exact h.owns _ _ _ e
      · intro n
        refine rawWrite (sp := .global) (n := n) val loc hd (by rw [h.pc,Int.toNat_of_nonneg nn];exact fetch) ?_
        exact replay_span_check (d := 32) (i := l.i)
          (allow := fun k j => Dense.ownsByte l.out l.a.n l.i (absAddr l.h k j)) room
          (fun k j => write (absAddr l.h k j))
    contradiction
  contradiction

end Verify
end ExpLUT.InitPTX
