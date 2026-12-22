import ExpLUT.InitStores

/-! The aligned st.local.v2.u64 path. Both words become live; each half
has its own event but the vector consumes only one instruction. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify
variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}

theorem rawDual {w : World} {lo hi : List Loc} {n v t a disp' : Nat}
    (val : (f.view w.e).val w.e (.disp p 64 disp') = some a)
    (loc : w.e.elems (.sp .local) 8 2 a = some [lo,hi])
    (src : regs w f d = some v) (src' : regs w f e = some t)
    (fetch : w.e.code[f.pc]? = some (none,.st .weak (.sp .local) 8 (.disp p 64 disp') [.reg d,.reg e]))
    (ok : w.allow (.acc ⟨lo,.write .weak (v%18446744073709551616)⟩) = true)
    (ok' : w.allow (.acc ⟨hi,.write .weak (t%18446744073709551616)⟩) = true) :
    run w (n+1) f =
      run {w with m := writeLE (writeLE w.m lo (v%18446744073709551616)) hi (t%18446744073709551616)} n f.adv := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.st .weak (.sp .local) 8 (.disp p 64 disp') [.reg d,.reg e]) = some q ∧
      q.out = ⟨[[.acc ⟨lo,.write .weak (v%18446744073709551616)⟩,
        .acc ⟨hi,.write .weak (t%18446744073709551616)⟩]],[]⟩ ∧ q.next = f.adv := by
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

theorem dualRoom {a : Nat} (neq : l.a ≠ ⟨.setup,false⟩)
    (room : a+16 ≤ l.a.bytes) (al : a%16 = 0) (m : Bytes) :
    (l.w m).e.elems (.sp .local) 8 2 (786432+a) =
      some [l.chunk a 8,l.chunk (a+8) 8] := by
  have at0 : (l.w m).e.locate (.sp .local) (8*2) (786432+a) = some (l.byte a) := by
    change ((l.a.kernel l.body).vars 0).locate (l.i/32) (l.i%32) .local (8*2) (786432+a) = _
    simp [Mode.kernel,KDecoded.vars,Vars.locate,Lane.byte,privatePlace,neq,
      show a < l.a.bytes by omega,al]
  simp only [Env.elems,at0,show List.range 2 = [0,1] by rfl,
    List.mapM_cons,Nat.zero_mul,Nat.add_zero,List.mapM_nil,Nat.one_mul,
    Nat.add_assoc 786432 a 8,Local.atChunk l m (a := a) (k := 8) (by omega),
    Local.atChunk l m (a := a+8) (k := 8) (by omega)]
  rfl

theorem Link.dual (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (none,.st .weak (.sp .local) 8 (.disp p 64 off) [.reg d,.reg e]))
    (ok : dualStep c s p off d e = some z) : Progress l c m₀ x m f z := by
  unfold dualStep at ok
  split at ok
  next v place =>
    split at ok
    next good =>
      cases ok
      obtain ⟨align,space,ne,hd,he⟩ := good
      obtain ⟨al,_,nn,w,hw,eq⟩ := h.offset place
      rw [h.region.mode] at space ne
      have val := disp (w := l.w m) (f := f) ((congrFun h.regs_eq p).trans hw) eq
        (by have := Local.bound l.a; omega)
      obtain ⟨a,low⟩ := Local.push l (a := v) (k := 8) h.fresh (x.reg d%B)
      obtain ⟨b,high⟩ := Local.push l (a := v+8) (k := 8) a.fresh (x.reg e%B)
      have bound : 0 < B := by decide
      have t := h.push a al (Nat.mod_lt _ bound) low
      have u := t.push b (by omega) (Nat.mod_lt _ bound) high
      refine ⟨f.adv,writeLE (writeLE m (l.chunk v 8) (x.reg d % B)) (l.chunk (v+8) 8) (x.reg e%B),1,le_rfl,?_,?_⟩
      · exact ⟨u.region,u.fresh,u.valued,u.resident,u.scratch,congrArg (·+1) h.pc,
          u.regs_eq,u.types,u.stored_eq,u.snapshot_eq,u.owns⟩
      · intro n
        exact rawDual val (dualRoom ne space align m) (h.useReg hd) (h.useReg he)
          (by rw [h.pc,Int.toNat_of_nonneg nn]; exact fetch)
          (Local.accept ..).2 (Local.accept ..).2
    contradiction
  contradiction

end Verify
end ExpLUT.InitPTX
