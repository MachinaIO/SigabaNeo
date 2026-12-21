import ExpLUT.DenseChecked

/-! From a forced mathematical instruction path to successful execution.
The static check supplies a decreasing rank only for silent transitions.
Each observed access pays for one more segment. Loads are checked against
the actual sparse overlay at their own step. -/

namespace ExpLUT
open Lachesis Lachesis.Front Replay
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace Checked

def integer : AluOp → Bool
  | .add _ | .sub _ | .mulLo _ | .mulHi .. | .mulWide .. | .madLo _ | .shl _
  | .cvt .. | .bfind .. | .brev _ | .shr .. | .setp .. | .selp | .xor _ | .and _ | .or _ | .not _ | .mov | .rem 64 false => true
  | _ => false

def lineOK (rank : Nat → Nat) (pc : Nat) : Guard Reg × Instr Reg → Bool
  | (none,.exit) => true
  | (_, .bra dst) => decide (rank dst < rank pc ∧ rank (pc+1) < rank pc)
  | (none,.alu o _ _) => integer o && decide (rank (pc+1) < rank pc)
  | (none,.ld .weak _ _ [_] _) | (none,.st .weak ..) => true
  | _ => false

def ranked (rank : Nat → Nat) (code : Code) :=
  code.zipIdx.all fun (ins,pc) => lineOK rank pc ins

def commit (accept : Ev Loc → Bool) (e : E) (init : Loc → Val)
    (m : Bytes) (x : Access) : Option Bytes :=
  if (x.record e).own.flatten.all accept then publish init m (x.record e) else none

private theorem mapLen {α β} {f : α → Option β} {xs : List α} {ys}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,hs,rfl⟩ := h
    simp [ih hs]

private theorem scalar {e : E} {sp k n ls} (h : e.elems sp k 1 n = some ls) :
    ∃ l, ls = [l] ∧ l.length = k := by
  simp only [Env.elems,show List.range 1 = [0] from rfl,List.mapM_cons,List.mapM_nil,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,l,hl,_,rfl,rfl⟩ := h
  exact ⟨l,rfl,by simpa using mapLen hl⟩

private theorem readBound {init m ls n} (h : readLE init m ls = some n) :
    n < 2^(8*ls.length) := by
  induction ls generalizing n with
  | nil => simp [readLE] at h; subst n; decide
  | cons l ls ih =>
    simp only [readLE,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    have bx : x < 256 := by
      unfold getByte at hx
      split at hx
      next b _ => cases hx; exact b.isLt
      next =>
        split at hx
        · split at hx <;> simp_all
        · contradiction
    have := ih hy
    rw [List.length_cons,Nat.mul_succ,pow_add]
    omega

private theorem deterministic {e : E} {s t : S} {o d srcs vs r input}
    (ok : integer o) (pc : e.code[s.pc]? = some (none,.alu o d srcs))
    (hf : s.fault = false) (args : srcs.mapM (s.val e) = some vs)
    (ar : srcs.length = o.arity) (force : Forced e s r t input) (eq : r = quiet) :
    o.unspec vs = none := by
  cases o <;> try rfl
  all_goals try simp [integer] at ok
  split at ok <;> try contradiction
  rename_i eqn
  cases eqn
  subst r
  match vs with
  | [x,y] =>
    by_cases h : y % 18446744073709551616 = 0
    · have alt (v : Nat) (small : v < 18446744073709551616) : (s.set d v).adv = t := by
        refine (force quiet _ ?_ (fun _ => rfl)).2
        unfold Valid
        rw [pc]
        exact ⟨v,by simp [step,hf,Guard.eval,Instr.step,args,ar,AluOp.gives,AluOp.unspec,h,
          small,quiet]⟩
      have bad := congrArg (fun z : S => z.regs d) ((alt 0 (by decide)).trans (alt 1 (by decide)).symm)
      simp [TState.set,TState.adv] at bad
    · simp [AluOp.unspec,h]
  | [] | [_] | _::_::_::_ => rfl

private def HasOut {e f g i} (x : Option (Issued e f g i)) (r : StepOut Loc) :=
  ∃ q, x = some q ∧ q.out = r

private def Issuable (e : E) (init : Loc → Val) (m : Bytes) (f : Replay.Frame)
    (g : Guard Reg) (i : Instr Reg) (r : StepOut Loc) :=
  HasOut (Replay.issue e init m f g i) r

private theorem issueLoad {e : E} {init m f sp k d a r t n}
    (valid : ∃ c : Choice (Instr.ld .weak sp k [d] a),
      step e (Replay.Frame.view f e) none (.ld .weak sp k [d] a) c = some (r,t))
    (pub : publish init m r = some n) :
    Issuable e init m f none (.ld .weak sp k [d] a) r ∧ r ≠ quiet := by
  obtain ⟨cs,stepOk⟩ := valid
  change List (Val × Nat) at cs
  cases ha : (f.view e).val e a with
  | none => simp [step,Guard.eval,Instr.step,loadStep,ha] at stepOk
  | some p =>
    cases hl : e.elems sp k 1 p with
    | none => simp [step,Guard.eval,Instr.step,loadStep,ha,hl] at stepOk
    | some ls =>
      obtain ⟨l,rfl,len⟩ := scalar hl
      have hf : (f.view e).fault = false := rfl
      by_cases good : cs.length = 1 ∧ ∀ z ∈ cs, Loaded k z.1 z.2
      · obtain ⟨⟨v,x⟩,rfl⟩ := List.length_eq_one_iff.mp good.1
        have ld : Loaded k v x := good.2 (v,x) List.mem_cons_self
        simp [step,Guard.eval,Instr.step,loadStep,hf,ha,hl,ld] at stepOk
        obtain ⟨rfl,rfl⟩ := stepOk
        cases v <;> simp [publish,event,guard] at pub
        rename_i y
        cases hr : readLE init m l with
        | none => simp [hr] at pub
        | some v =>
          have yv : v = y := by by_contra ne; simp [hr,ne] at pub
          subst y
          have lt := readBound hr
          rw [len] at lt
          refine ⟨?_,by simp [quiet]⟩
          unfold Issuable
          rw [Replay.issue]
          split
          · grind
          next z hz =>
            have eq : z = p := by grind
            subst z
            simp only [List.length_singleton]
            split
            · grind
            next ls hls =>
              have eq : ls = [l] := by grind
              subst ls
              simp [HasOut,hr,Loaded,Nat.mod_eq_of_lt lt]
      · simp [step,Guard.eval,Instr.step,loadStep,hf,ha,hl,guard] at stepOk
        rw [ite_eq_right good] at stepOk
        contradiction

/-- A static mask may only replace an instruction by an impossible step.
An empty mov has the wrong arity. A successful path in the masked program
therefore supplies a ranked, unchanged instruction at every visited PC. -/
def impossible : Guard Reg × Instr Reg := (none,.alu .mov 0 [])

def Mask (original masked : Code) :=
  masked.length = original.length ∧ ∀ pc : Nat, masked[pc]? = original[pc]? ∨ masked[pc]? = some impossible

private theorem selected {e : E} {masked rank} {s : S} {r t}
    (mask : Mask e.code masked) (code : ranked rank masked)
    (hf : s.fault = false) (v : Valid {e with code := masked} s r t) :
    (∀ g i, e.code[s.pc]? = some (g,i) → lineOK rank s.pc (g,i) = true) ∧
    ∀ r t, Valid {e with code := masked} s r t ↔ Valid e s r t := by
  have same : masked[s.pc]? = e.code[s.pc]? := by
    rcases mask.2 s.pc with same|bad
    · exact same
    · unfold Valid at v
      simp only [bad,impossible] at v
      obtain ⟨c,h⟩ := v
      simp [step,hf,Guard.eval,Instr.step,AluOp.arity] at h
  have ok (g i) (atpc : masked[s.pc]? = some (g,i)) :=
    List.all_eq_true.mp code ((g,i),s.pc) (List.mem_zipIdx_iff_getElem?.mpr atpc)
  refine ⟨fun g i eq => ok g i (same.trans eq),?_⟩
  intro out dst
  unfold Valid
  simp only [← same]
  cases h : masked[s.pc]? with
  | none => rfl
  | some a =>
    obtain ⟨g,i⟩ := a
    have line : lineOK rank s.pc (g,i) = true := ok g i h
    unfold lineOK at line
    split at line
    all_goals try contradiction
    all_goals
      rename_i eq
      cases eq
      first
      | rfl
      | simp [step,Guard.eval,Instr.step,mask.1]

private theorem available {e : E} {init m f r t n input rank}
    (code : ∀ g i, e.code[f.pc]? = some (g,i) → lineOK rank f.pc (g,i) = true)
    (v : Valid e (Replay.Frame.view f e) r t)
    (force : Forced e (f.view e) r t input) (pub : publish init m r = some n) :
    (∃ g i, e.code[f.pc]? = some (g,i) ∧ Issuable e init m f g i r) ∧
    (r = quiet → rank t.pc < rank f.pc) := by
  unfold Valid at v
  rw [show (f.view e).pc = f.pc from rfl] at v
  split at v
  · rename_i g i fetch
    have ok : lineOK rank f.pc (g,i) := code g i fetch
    have hf : (f.view e).fault = false := rfl
    unfold lineOK at ok
    split at ok
    · rename_i eq
      cases eq
      obtain ⟨c,h⟩ := v
      simp [step,hf,Guard.eval,Instr.step] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,_,fetch,_,rfl,rfl⟩,by simp [quiet]⟩
    · rename_i guard' dst eq
      cases eq
      obtain ⟨c,h⟩ := v
      have dec := of_decide_eq_true ok
      cases hg : g.eval e (f.view e) with
      | none => simp [step,hf,hg] at h
      | some b =>
        cases b <;> simp [step,hf,hg,Instr.step] at h <;> obtain ⟨rfl,rfl⟩ := h
        · exact ⟨⟨_,_,fetch,by unfold Issuable; rw [Replay.issue]; split <;> first | exact ⟨_,rfl,rfl⟩ | grind⟩,fun _ => dec.2⟩
        · exact ⟨⟨_,_,fetch,by unfold Issuable; rw [Replay.issue]; split <;> first | exact ⟨_,rfl,rfl⟩ | grind⟩,fun _ => dec.1⟩
    · rename_i o d srcs eq
      cases eq
      obtain ⟨c,h⟩ := v
      change Nat at c
      cases args : srcs.mapM ((f.view e).val e) with
      | none => simp [step,hf,Guard.eval,Instr.step,args] at h
      | some vs =>
        by_cases hc : srcs.length = o.arity ∧ o.gives vs c
        · simp [step,hf,Guard.eval,Instr.step,args,hc] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          have hu := deterministic ok.1 fetch hf args hc.1 force rfl
          refine ⟨⟨_,_,fetch,?_⟩,fun _ => ok.2⟩
          unfold Issuable
          rw [Replay.issue]
          split
          · grind
          next xs heq =>
            have : xs = vs := by grind
            subst xs
            simp [HasOut,hc.1,hu,quiet]
        · simp [step,hf,Guard.eval,Instr.step,args,guard,hc] at h
    · rename_i eq
      cases eq
      obtain ⟨yes,ne⟩ := issueLoad v pub
      exact ⟨⟨_,_,fetch,yes⟩,fun eq => False.elim (ne eq)⟩
    · rename_i sp k a xs eq
      cases eq
      obtain ⟨c,h⟩ := v
      cases ha : (f.view e).val e a with
      | none => simp [step,hf,Guard.eval,Instr.step,ha] at h
      | some p =>
        cases hl : e.elems sp k xs.length p <;>
          cases hv : xs.mapM ((f.view e).val e) <;>
          simp [step,hf,Guard.eval,Instr.step,ha,hl,hv] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨⟨_,_,fetch,?_⟩,by simp [quiet]⟩
        unfold Issuable
        rw [Replay.issue]
        split
        · grind
        next z hz =>
          have : z = p := by grind
          subst z
          split
          · rename_i ls vs lhs rhs
            have : _ := Option.some.inj (lhs.symm.trans hl)
            have : _ := Option.some.inj (rhs.symm.trans hv)
            subst ls vs
            exact ⟨_,rfl,rfl⟩
          · grind
    · contradiction
  · contradiction


private theorem advance {e : E} {init m f r t n input rank accept masked}
    (mask : Mask e.code masked) (code : ranked rank masked)
    (v : Valid {e with code := masked} (Replay.Frame.view f e) r t)
    (force : Forced {e with code := masked} (f.view e) r t input) (pub : publish init m r = some n)
    (pass : r.own.flatten.all accept = true) (fuel : Nat) :
    ∃ u : Replay.Frame, u.view e = t ∧ (r = quiet → rank t.pc < rank f.pc) ∧
      drive accept e init e.code.toArray (fuel+1) f m =
        if r = done then some ⟨u,n⟩ else drive accept e init e.code.toArray fuel u n := by
  obtain ⟨atpc,iff⟩ := selected (e := e) mask code rfl v
  have force' : Forced e (f.view e) r t input := fun a b ha => force a b ((iff _ _).mpr ha)
  obtain ⟨⟨g,i,fetch,q,hq,out⟩,dec⟩ := available (e := e) (f := f) atpc ((iff _ _).mp v) force' pub
  have valid : Valid e (f.view e) q.out (q.next.view e) := by
    unfold Valid
    rw [show (f.view e).pc = f.pc from rfl,fetch]
    exact q.legal
  refine ⟨q.next,(force' _ _ valid (fun _ => out)).2,dec,?_⟩
  rw [drive,List.getElem?_toArray,fetch]
  simp only [hq,out,pass,ite_true,pub]

private theorem replayPath {e : E} {init : Loc → Val} {accept : Ev Loc → Bool} {rank cap masked}
    (mask : Mask e.code masked) (code : ranked rank masked) (bounded : ∀ pc, rank (pc+1) < rank pc + cap) (exit : accept .exit = true)
    {s tr cut} (path : Path {e with code := masked} cut s tr) (closed : cut = fun _ => False)
    {f : Replay.Frame} {m n : Bytes} {fuel : Nat} (view : f.view e = s)
    (budget : tr.length * cap + rank s.pc < fuel)
    (mem : tr.foldlM (commit accept e init) m = some n) :
    ∃ u, drive accept e init e.code.toArray fuel f m = some ⟨u,n⟩ ∧ u.pc = e.code.length := by
  induction path generalizing f fuel m with
  | reached hf h => rw [closed] at h; contradiction
  | @stop s t _ _ v endpc _ force =>
    subst s
    cases fuel with
    | zero => omega
    | succ fuel =>
      have meq : m = n := Option.some.inj mem
      subst n
      obtain ⟨u,eq,_,next⟩ := advance mask code v force
        (show publish init m done = some m from rfl)
        (by simpa [done] using exit) fuel
      exact ⟨u,by simpa using next, (congrArg TState.pc eq).trans (endpc.trans mask.1)⟩
  | @jump s t tr _ v force _ ih | @silent s t tr _ v _ force _ ih =>
    subst s
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨u,eq,dec,next⟩ := advance (accept := accept) mask code v force
        (show publish init m quiet = some m from rfl) rfl fuel
      rw [next,ite_eq_right (by simp [quiet,done])]
      refine ih eq ?_ mem
      have lt := dec rfl
      change tr.length * cap + rank f.pc < fuel+1 at budget
      omega
  | @access s t tr a _ v stepPC force _ ih =>
    subst s
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at mem
      obtain ⟨k,hk,endmem⟩ := mem
      unfold commit at hk
      split at hk
      next pass =>
        obtain ⟨u,eq,_,next⟩ := advance mask code v force hk pass fuel
        rw [next,ite_eq_right (by cases a <;> simp [Access.record,done])]
        refine ih eq ?_ endmem
        rw [List.length_cons,Nat.succ_mul] at budget
        rw [stepPC]
        have := bounded (f.view e).pc
        omega
      · contradiction

end Checked

theorem progress_checked_tail {e : E} {init : Loc → Val} {accept : Ev Loc → Bool} {rank cap masked}
    (mask : Checked.Mask e.code masked)
    (code : Checked.ranked rank masked) (bounded : ∀ pc, rank (pc+1) < rank pc + cap)
    (exit : accept .exit = true) {tr} {f : Replay.Frame}
    (path : Progress {e with code := masked} (f.view e) tr)
    {m n : Bytes} {fuel : Nat} (budget : tr.length*cap + rank f.pc < fuel)
    (mem : tr.foldlM (Checked.commit accept e init) m = some n) :
    ∃ u, Checked.drive accept e init e.code.toArray fuel f m = some ⟨u,n⟩ ∧
      u.pc = e.code.length :=
  Checked.replayPath mask code bounded exit path rfl rfl budget mem

#print axioms progress_checked_tail

theorem progress_checked_mask {e : E} {init : Loc → Val} {accept : Ev Loc → Bool} {rank cap masked}
    (mask : Checked.Mask e.code masked)
    (code : Checked.ranked rank masked) (bounded : ∀ pc, rank pc < cap)
    (exit : accept .exit = true) {tr} (path : Progress {e with code := masked} e.start tr)
    {m n : Bytes} {fuel : Nat} (budget : (tr.length+1)*cap ≤ fuel)
    (mem : tr.foldlM (Checked.commit accept e init) m = some n) :
    ∃ u, Checked.drive accept e init e.code.toArray fuel {pc := e.entry} m = some ⟨u,n⟩ ∧
      u.pc = e.code.length := by
  refine Checked.replayPath mask code (cap := cap) (fun pc => by have := bounded (pc+1); omega) exit path rfl (by simp [Replay.Frame.view,Env.start]) ?_ mem
  rw [Nat.succ_mul] at budget
  have := bounded e.start.pc
  omega

#print axioms progress_checked_mask

theorem progress_checked {e : E} {init : Loc → Val} {accept : Ev Loc → Bool} {rank cap}
    (code : Checked.ranked rank e.code) (bounded : ∀ pc, rank pc < cap)
    (exit : accept .exit = true) {tr} (path : Progress e e.start tr)
    {m n : Bytes} {fuel : Nat} (budget : (tr.length+1)*cap ≤ fuel)
    (mem : tr.foldlM (Checked.commit accept e init) m = some n) :
    ∃ u, Checked.drive accept e init e.code.toArray fuel {pc := e.entry} m = some ⟨u,n⟩ ∧
      u.pc = e.code.length := by
  exact progress_checked_mask (e := e) ⟨rfl,fun _ => .inl rfl⟩ code bounded exit path budget mem

#print axioms progress_checked
end ExpLUT
