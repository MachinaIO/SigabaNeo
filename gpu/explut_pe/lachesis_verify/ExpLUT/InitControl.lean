import ExpLUT.InitReads

/-! Discharge both possible paths at data-dependent short branches.
The skipped instruction's destination can be undefined on the taken
branch of the two-instruction idiom. It is forgotten after the join. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify
variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}


theorem Regs.forget {p : Args} {r q : RF} {a : Tags} (h : Regs p a r)
    (same : ∀ i, i ≠ d → q i = r i) : Regs p (a.setIfInBounds d none) q := by
  intro i t ok
  by_cases eq : d = i
  · subst i
    simp [get,Array.getElem?_setIfInBounds] at ok
    split at ok <;> contradiction
  · simp only [get,Array.getElem?_setIfInBounds_ne eq] at ok
    rw [same _ (Ne.symm eq)]
    exact h _ _ ok

theorem Regs.unknown {p : Args} {r : RF} {a : Tags} {v : Nat} (h : Regs p a r)
    (live : r d = some v) : Regs p (a.setIfInBounds d (some .data)) r := by
  have eq : put r d v = r := by
    funext i
    by_cases h : i = d <;> simp [put,h,live]
  exact eq ▸ set h (i := d) (x := v) (t := .data) trivial

theorem Link.renew (h : Link l c m₀ s x m f) {pc : Nat} {a : Tags} {r : RF}
    {g : Replay.Frame} (pc' : g.pc = pc) (rg : regs (l.w m) g = r)
    (good : Regs l.p a r) :
    Link l c m₀ ⟨pc,a,s.live⟩ {x with r} m g :=
  ⟨h.region,h.fresh,h.valued,h.resident,h.scratch,pc',rg,good,h.stored_eq,h.snapshot_eq,h.owns⟩

theorem arbitraryBranch {w : World} {flag pc n v : Nat}
    (fetch : w.e.code[f.pc]? = some (some (flag,true),.bra pc))
    (test : regs w f flag = some v) :
    run w (n+1) f = run w n (if v = 0 then f.adv else {f with pc}) := by
  have guard : Guard.eval w.e (f.view w.e) (some (flag,true)) = some (v != 0) := by
    unfold regs at test
    simp [Guard.eval,TState.val,test]
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have ok : ∃ q, Replay.issue w.e w.init w.m f (some (flag,true)) (.bra pc) = some q ∧
      q.out = quiet ∧ q.next = (if v = 0 then f.adv else {f with pc}) := by
    rw [Replay.issue]
    split
    · grind
    next t eq =>
      have h : t = (v != 0) := by grind
      subst t
      by_cases hv : v = 0 <;> simp [hv]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,quiet,publish,done]

variable {flag pc : Nat} {b : Bank} {u : Nat}

theorem Link.test (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (some (flag,true),.bra pc))
    (init : (get s.r flag).isSome) (n : Nat) :
    run (l.w m) (n+1) f =
      run (l.w m) n (if x.reg flag = 0 then f.adv else {f with pc}) :=
  arbitraryBranch (by rw [h.pc]; exact fetch) (h.useReg init)

theorem Link.bypassLoad (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (some (flag,true),.bra (s.pc+2)))
    (init : (get s.r flag).isSome)
    (line : l.body[s.pc+1]? = some (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off)))
    (place : addr c s p off = some (b,u)) (read : c.canRead b u)
    (live : (get s.r d).isSome) :
    Progress l c m₀ x m f
      ⟨⟨s.pc+2,s.r.setIfInBounds d (some .data),s.live⟩,2,.skip flag d b u none⟩ := by
  by_cases eq : x.reg flag = 0
  · obtain ⟨g,rg,pg,run⟩ := h.fetchWord place read d f.adv h.regs_eq
      (by rw [show f.adv.pc = s.pc+1 by rw [Replay.Frame.adv];simp [h.pc]];exact line)
    refine ⟨g,m,2,le_rfl,?_,fun n => ?_⟩
    · simp only [Data.exec,ite_eq_left eq]
      exact h.renew (by rw [pg];simp [Replay.Frame.adv,h.pc]) rg (set h.types (t := .data) trivial)
    · rw [h.test fetch init (n+1),ite_eq_left eq,run]
  · refine ⟨{f with pc := s.pc+2},m,1,by simp,?_,fun n => ?_⟩
    · simp only [Data.exec,ite_eq_right eq]
      exact h.renew rfl h.regs_eq (h.types.unknown (h.regs_eq ▸ h.useReg live))
    · rw [h.test fetch init,ite_eq_right eq]

theorem Link.bypassSub (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (some (flag,true),.bra (s.pc+3)))
    (init : (get s.r flag).isSome)
    (line : l.body[s.pc+1]? = some (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off)))
    (line' : l.body[s.pc+2]? = some (none,.alu (.sub 64) e [.reg d,.reg e]))
    (place : addr c s p off = some (b,u)) (read : c.canRead b u)
    (ne : d ≠ e) (live : (get s.r e).isSome) :
    Progress l c m₀ x m f
      ⟨⟨s.pc+3,(s.r.setIfInBounds d none).setIfInBounds e (some .data),s.live⟩,
       3,.skip flag d b u (some e)⟩ := by
  have he : x.r e = some (x.reg e) := h.regs_eq ▸ h.useReg live
  by_cases eq : x.reg flag = 0
  · obtain ⟨g,rg,pg,load⟩ := h.fetchWord place read d f.adv h.regs_eq
      (by rw [show f.adv.pc = s.pc+1 by simp [Replay.Frame.adv,h.pc]];exact line)
    have pc : g.pc = s.pc+2 := by rw [pg];simp [Replay.Frame.adv,h.pc]
    let r := put x.r d (x.words b u)
    have cyc : Cycle (l.w m) r (none,.alu (.sub 64) e [.reg d,.reg e])
        (put r e ((AluOp.sub 64).apply [x.words b u,x.reg e])) := by
      apply alu [x.words b u,x.reg e] _ _ rfl rfl rfl
      simp [arg,r,put,Ne.symm ne,he]
    obtain ⟨g',rg',pg',sub⟩ := cyc g rg (by rw [pc];exact line')
    have tags : Regs l.p (s.r.setIfInBounds d none) r :=
      h.types.forget fun i hi => by simp [r,put,hi]
    refine ⟨g',m,3,le_rfl,?_,fun n => ?_⟩
    · simp only [Data.exec,ite_eq_left eq]
      exact h.renew (pg'.trans (by rw [pc])) rg' (set tags (t := .data) trivial)
    · rw [h.test fetch init (n+2),ite_eq_left eq,load (n+1),sub]
  · refine ⟨{f with pc := s.pc+3},m,1,by simp,?_,fun n => ?_⟩
    · simp only [Data.exec,ite_eq_right eq]
      exact h.renew rfl h.regs_eq
        ((h.types.forget (d := d) (q := x.r) (fun _ _ => rfl)).unknown he)
    · rw [h.test fetch init,ite_eq_right eq]

theorem Link.short (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (some (flag,true),.bra pc))
    (live : (get s.r flag).isSome)
    (ok : bypass c l.body.toArray s flag pc = some z) :
    Progress l c m₀ x m f z := by
  unfold bypass at ok
  simp only [List.getElem?_toArray] at ok
  split at ok
  next d p off line =>
    split at ok
    next b u place =>
      split at ok
      next read =>
        split at ok
        next good =>
          obtain ⟨rfl,init⟩ := good
          cases ok
          exact h.bypassLoad fetch live line place read init
        next _ =>
          split at ok
          next e d' e' line' =>
            split at ok
            next good =>
              obtain ⟨rfl,rfl,rfl,ne,src⟩ := good
              cases ok
              exact h.bypassSub fetch live line line' place read ne src
            contradiction
          contradiction
      contradiction
    contradiction
  contradiction

theorem Link.cond (h : Link l c m₀ s x m f)
    (fetch : l.body[s.pc]? = some (some (flag,true),.bra pc))
    (ok : testStep c l.body.toArray s flag pc = some z) : Progress l c m₀ x m f z := by
  unfold testStep at ok
  split at ok
  next v init =>
    cases ok
    obtain ⟨w,hw,hv⟩ := h.types _ _ init
    have test : x.reg flag = v := by simp [Data.reg,hw,show w = v from hv]
    refine ⟨if v = 0 then f.adv else {f with pc},m,1,le_rfl,?_,fun n => ?_⟩
    · apply h.renew
      · split <;> simp_all only [Replay.Frame.adv,h.pc]
      · split <;> exact h.regs_eq
      · exact h.types
    · rw [h.test fetch (by rw [init];rfl),test]
  next t _ init => exact h.short fetch (by rw [init];rfl) ok
  contradiction

end Verify
end ExpLUT.InitPTX
