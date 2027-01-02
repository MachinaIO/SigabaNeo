import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBatch

/-! # Termination and results of the tape-bounded rejection loop -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 8500000


namespace Draw
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {g : Goal p a.state.row} {o : Digit}

theorem Valid.result (h : a.Valid) (yes : a.run n pos = some o) :
    o.value < 2^64 ∧ o.pos < 2^38 := by
  induction n generalizing pos with
  | zero => simp [run] at yes
  | succ n ih =>
    rw [run] at yes
    split at yes
    next hp =>
      split at yes
      next => exact ih yes
      next no =>
        split at yes
        next => contradiction
        next =>
          split at yes
          next =>
            have := a.winner_le pos
            have w := h.advance_range (show pos ≤ p.limit by omega)
              (show a.winner pos < 8 by omega)
            cases yes
            exact ⟨a.value_lt _ _,w.2⟩
          next => exact ih yes
    next => contradiction

def guarded (a : Draw p) (pos i : ℕ) :=
  if pos+a.pace ≤ p.limit then a.start pos i else a.state.sampled i none

theorem Valid.guard (h : a.Valid) (u : p.Id) (hp : pos < 2^38) (i : ℕ) :
    Through (p.prog heap) u blank blank M (a.retry pos i) M (a.guarded pos i) := by
  have b := h.state.plan.budget
  have l := h.pace_eq
  have fit : taken (bit (Cmp.le.on 64 false ((pos+a.pace)%2^64) p.limit)) =
      decide (pos+a.pace ≤ p.limit) := by
    rw [taken_bit,Nat.mod_eq_of_lt (show pos+a.pace < 2^64 by omega)]
    simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
      Nat.mod_eq_of_lt (show p.limit < 2^64 by omega),
      Nat.mod_eq_of_lt (show pos+a.pace < 2^64 by omega),Int.ofNat_le]
  unfold guarded
  split
  next e =>
    rw [decide_eq_true e] at fit
    refine through (C:=gadget_kernel.body) (path:=.block 4 [] (.branch true .stop)) rfl ?_
    exact path%[4,congrArg some fit,rfl,rfl,kept% 55]
  next e =>
    rw [decide_eq_false e] at fit
    refine through (C:=gadget_kernel.body) (path:=.block 4 [] (.branch false .stop)) rfl ?_
    exact path%[4,congrArg some fit,rfl,rfl,kept% 44]

def delivered (a : Draw p) (out : Option Digit) (i : ℕ) := a.state.sampled i out

theorem Valid.rounds (h : a.Valid) (access : Allows g) (f : Source p g.heap a.tape M)
    (enough : p.limit ≤ pos+n)
    (tail : ∀ N, (∀ l, ¬p.workspace a.state.row l → M l = N l) →
      Complete g N (Octet.At p (a.delivered (a.run n pos)))) :
    Complete g M (Octet.At p (a.guarded pos)) := by
  have pace := h.pace_eq
  induction n generalizing pos M with
  | zero =>
    have no : ¬pos+a.pace ≤ p.limit := by omega
    rw [show a.guarded pos = a.delivered none by funext i;exact ite_eq_right no]
    exact tail M (fun _ _ => rfl)
  | succ n ih =>
    rw [run] at tail
    by_cases fits : pos+a.pace ≤ p.limit
    case neg =>
      rw [ite_eq_right fits] at tail
      rw [show a.guarded pos = a.delivered none by funext i;exact ite_eq_right fits]
      exact tail M (fun _ _ => rfl)
    rw [ite_eq_left fits] at tail
    have enter : a.guarded pos = a.start pos := by funext i;exact ite_eq_left fits
    rw [enter]
    have hp : pos ≤ p.limit := by omega
    refine batch h access f hp ?_
    by_cases empty : a.winner pos = 8
    · rw [ite_eq_left empty] at tail
      have lt : pos+8*a.pace < 2^38 := by have := h.state.plan.budget;omega
      have next := ih (pos:=pos+8*a.pace) f (by omega) tail
      have again := next.pure (v:=a.retry (pos+8*a.pace)) (fun t => h.guard t lt _)
      exact again.pure (fun t => h.empty (P:=p.prog g.heap) (t:=t) rfl hp empty _)
    rw [ite_eq_right empty] at tail
    have win := lt_of_le_of_ne (a.winner_le pos) empty
    refine broadcast h hp win ?_
    by_cases short : (a.tied pos && decide (p.limit < a.used pos+3)) = true
    · rw [ite_eq_left short] at tail
      obtain ⟨tie,le⟩ := Bool.and_eq_true_iff.mp short
      exact (tail M (fun _ _ => rfl)).pure fun t =>
        h.late (P:=p.prog g.heap) (t:=t) rfl hp win tie (of_decide_eq_true le) _
    rw [ite_eq_right short] at tail
    have room : a.tied pos = true → a.used pos+3 ≤ p.limit := by
      intro tie
      rw [tie,Bool.true_and,decide_eq_true_eq] at short
      exact not_lt.mp short
    refine judge h access f hp win room ?_
    intro N eq
    have after : Complete g N (Octet.At p (fun i =>
        if a.accept pos (a.winner pos) then a.state.sampled i (some (a.accepted pos))
        else a.retry (a.advance pos) i)) := by
      by_cases ok : a.accept pos (a.winner pos) = true
      · rw [ite_eq_left ok] at tail
        simp only [ite_eq_left ok]
        exact tail N eq
      rw [ite_eq_right ok] at tail
      simp only [ite_eq_right ok]
      have r := h.advance_range hp win
      have next := ih (pos:=a.advance pos) (f.carry eq) (by omega)
        (fun L keep => tail L fun l miss => (eq l miss).trans (keep l miss))
      exact next.pure (fun t => h.guard t r.2 _)
    exact after.pure fun t => finish (P:=p.prog g.heap) (t:=t) rfl a pos _
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
