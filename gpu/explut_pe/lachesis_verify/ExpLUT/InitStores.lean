import ExpLUT.InitCircuit

/-! Scalar and vector stores. A vector of two u32s consists of two
ordered little-endian writes and updates a single packed private word. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}

theorem rawWrite {w : World} {ls : List Loc} {n v a disp' : Nat} {sp : Space}
    (val : (f.view w.e).val w.e (.disp p 64 disp') = some a)
    (loc : w.e.elems (.sp sp) 8 1 a = some [ls])
    (src : regs w f d = some v)
    (fetch : w.e.code[f.pc]? = some (none,.st .weak (.sp sp) 8 (.disp p 64 disp') [.reg d]))
    (ok : w.allow (.acc ⟨ls,.write .weak (v%B)⟩) = true) :
    run w (n+1) f = run {w with m := writeLE w.m ls (v%B)} n f.adv := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.st .weak (.sp sp) 8 (.disp p 64 disp') [.reg d]) = some q ∧
      q.out = ⟨[[.acc ⟨ls,.write .weak (v%B)⟩]],[]⟩ ∧ q.next = f.adv := by
    rw [Replay.issue]
    have data : [Src.reg d].mapM (TState.val w.e (f.view w.e)) = some [v] := by
      change (f.view w.e).regs d = some v at src
      simp [TState.val,src]
    split
    · grind only
    next u h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst u
      simp only [List.length_cons,List.length_nil]
      split
      next bs vs hl hv =>
        have el := Option.some.inj (hl.symm.trans loc)
        have ev := Option.some.inj (hv.symm.trans data)
        subst bs vs
        simp [B]
      · grind only
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,done]

theorem rawPair {w : World} {lo hi : List Loc} {n v t a disp' : Nat}
    (val : (f.view w.e).val w.e (.disp p 64 disp') = some a)
    (loc : w.e.elems (.sp .local) 4 2 a = some [lo,hi])
    (src : regs w f d = some v) (src' : regs w f e = some t)
    (fetch : w.e.code[f.pc]? = some (none,.st .weak (.sp .local) 4 (.disp p 64 disp') [.reg d,.reg e]))
    (ok : w.allow (.acc ⟨lo,.write .weak (v%4294967296)⟩) = true)
    (ok' : w.allow (.acc ⟨hi,.write .weak (t%4294967296)⟩) = true) :
    run w (n+1) f =
      run {w with m := writeLE (writeLE w.m lo (v%4294967296)) hi (t%4294967296)} n f.adv := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.st .weak (.sp .local) 4 (.disp p 64 disp') [.reg d,.reg e]) = some q ∧
      q.out = ⟨[[.acc ⟨lo,.write .weak (v%4294967296)⟩,
        .acc ⟨hi,.write .weak (t%4294967296)⟩]],[]⟩ ∧ q.next = f.adv := by
    rw [Replay.issue]
    have data : [Src.reg d,.reg e].mapM (TState.val w.e (f.view w.e)) = some [v,t] := by
      change (f.view w.e).regs d = some v at src
      change (f.view w.e).regs e = some t at src'
      simp [TState.val,src,src']
    split
    · grind only
    next u h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst u
      simp only [List.length_cons,List.length_nil]
      split
      next bs vs hl hv =>
        have el := Option.some.inj (hl.symm.trans loc)
        have ev := Option.some.inj (hv.symm.trans data)
        subst bs vs
        simp
      · grind only
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,ok',publish,event,done]

theorem pack32_lt (v t : Nat) : pack32 v t < B := by unfold pack32 B; omega

theorem pack32_low (v t : Nat) {j : Nat} (hj : j < 4) :
    byteOf (pack32 v t) j = byteOf (v%4294967296) j := by
  apply Fin.ext
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp [byteOf,pack32,bits] <;> omega

theorem pack32_hi (v t : Nat) {j : Nat} (hj : j < 4) :
    byteOf (pack32 v t) (4+j) = byteOf (t%4294967296) j := by
  apply Fin.ext
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp [byteOf,pack32,bits] <;> omega

theorem pairRoom {a : Nat} (room : a+8 ≤ l.a.bytes) (al : a%8 = 0) (m : Bytes) :
    (l.w m).e.elems (.sp .local) 4 2 (786432+a) =
      some [l.chunk a 4,l.chunk (a+4) 4] := by
  simp only [Env.elems,show 4*2 = 8*1 from rfl,Local.atWord l m (by omega) al,
    show List.range 2 = [0,1] by rfl,List.mapM_cons,Nat.zero_mul,Nat.add_zero,
    List.mapM_nil,Nat.one_mul,Nat.add_assoc 786432 a 4,Local.atChunk l m (a := a) (k := 4) (by omega),
    Local.atChunk l m (a := a+4) (k := 4) (by omega)]
  rfl

theorem acceptHalf (l : Lane) (m : Bytes) (a t : Nat) :
    (l.w m).allow (.acc ⟨l.chunk a 4,.write .weak t⟩) = true := by
  simp [Lane.w,Mode.world,Dense.checkEvent,Lane.chunk,Lane.byte,Dense.checkByte,
    privatePlace,List.all_eq_true]

theorem Link.useReg (h : Link l c m₀ s x m f) (ok : (get s.r d).isSome) :
    regs (l.w m) f d = some (x.reg d) := by
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨v,hv,_⟩ := h.types _ _ ht
  rw [h.regs_eq,Data.reg,hv];rfl

theorem Link.push (h : Link l c m₀ s x m f) {u : Bytes} {v w : Nat}
    (same : Local.Same l.h m u) (al : v%8 = 0) (small : w < B)
    (bytes : ∀ t, u[l.byte t]? = if v ≤ t ∧ t < v+8 then
      some (byteOf w (t-v)) else m[l.byte t]?) :
    Link l c m₀ ⟨s.pc+1,s.r,s.live.setIfInBounds (v/8) true⟩ (x.save v w) u f.adv := by
  refine ⟨h.region,same.fresh,h.valued,?_,?_,congrArg (·+1) h.pc,h.regs_eq,h.types,
    same.stored.trans h.stored_eq,same.snapshot.trans h.snapshot_eq,h.owns⟩
  · intro b a hv hr j hj
    rw [same.snapshot]; exact h.resident b a hv hr j hj
  intro a ha hh
  by_cases eq : a = v
  · subst a
    simp only [Data.save,ite_true]
    refine ⟨small,fun j hj => ?_⟩
    rw [bytes,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rw [Array.getElem?_setIfInBounds_ne (by omega)] at hh
  simp only [Data.save,ite_eq_right eq]
  obtain ⟨bound,old⟩ := h.scratch a ha hh
  refine ⟨bound,fun j hj => ?_⟩
  rw [bytes,ite_eq_right (by omega),old j hj]

end Verify
end ExpLUT.InitPTX
