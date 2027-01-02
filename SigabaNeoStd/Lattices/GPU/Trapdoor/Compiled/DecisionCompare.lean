import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionExact
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Comparing the same 192-bit ticket to both cutoffs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 65536
set_option maxHeartbeats 9500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ} {a : Side} {u v : ℕ}

def limitPoint (p : Plan) (x y : ℕ) := point 3244 (p.limitRegs x y)

def compared (p : Plan) (x y : ℕ) (a : Side) (ok : Bool) :=
  match a,ok with
  | .upper, true => p.endPoint y (some true)
  | .upper, false => p.limitPoint x y
  | .lower, true => p.endPoint y none
  | .lower, false => p.endPoint y (some false)

def unequal (p : Plan) (x y : ℕ) (a : Side) (u v : ℕ) :=
  point (a.lex.stop+9) ((a.lex.temp+4,u)::(a.lex.temp+3,v)::p.across x y a)

theorem ordering (e : p.mode = .refill) (heap : List Alloc) (M : Mem) (x y : ℕ)
    (a : Side) (hu : u < 2^32) (hv : v < 2^32) :
    Through (p.prog heap) lead blank blank M (p.unequal x y a u v) M
      (p.compared x y a (decide (u < v))) := by
  have hc := (p.device heap).code lead
  rw [e] at hc
  have test := ltU_eq hu hv
  have br := lt_branch hu hv
  unfold unequal across limitRegs lateRegs contractWords lowDigits
  rw [e]
  cases a with
  | upper =>
    by_cases k : u < v
    · rw [decide_eq_true k] at br ⊢
      simp only [compared,endPoint,contractWords,e]
      refine through (path:=.block 2 [] (.branch true .stop)) hc ?_
      exact path%[2,congrArg some br,rfl,rfl,kept% 13]
    · rw [decide_eq_false k] at br ⊢
      simp only [compared,limitPoint,limitRegs,lateRegs,contractWords,lowDigits,e]
      refine through (path:=.block 2 [] (.branch false .stop)) hc ?_
      exact path%[2,congrArg some br,rfl,rfl,kept% 23]
  | lower =>
    have h : choose 2 0 (ltU 32 u v) = Screen.code
        (if decide (u < v) then none else some false) := by
      rw [test];cases decide (u < v) <;> rfl
    cases k : decide (u < v) <;>
      simp only [compared,endPoint,contractWords,e,k] at h ⊢ <;>
      refine through (path:=.block 2 [] .stop) hc ?_ <;>
      exact path%[2,rfl,rfl,congrArg some h,kept% 12]

theorem Link.checkTicket (b : p.Link heap d) (e : p.mode = .refill)
    (a : Side) (fb : p.Fallback heap d x M)
    (stored : p.Holds M a.slot 6 (p.value x y a)) :
    Moves (p.prog heap) lead p.readSet blank M M (p.lexIn x y a)
      (p.compared x y a (decide (d.ticket < p.value x y a))) := by
  have hc := (p.device heap).code lead
  rw [e] at hc
  have room : 43+a.lex.size ≤ p.mode.frameSpace.words := by rw [a.size,p.space e];decide
  have fit : a.slot+a.lex.size ≤ p.mode.frameSpace.words := by rw [a.size];exact side_room e a
  have arr := Depot.arrays a.lex (p.localMemory heap lead)
    (p:=d.ticket) (q:=p.value x y a) (M:=M) (a:=43) (b:=a.slot)
    (by rw [a.size];exact fb.2.2 e) (by rwa [a.size]) room fit
    (R:=p.readSet) (fun _ h => .inr (h.elim (fun u => u.whole room) (fun v => v.whole fit)))
  intro s hs
  obtain ⟨z,path,safe,fr,res⟩ := Lex.run (N:=M) a.listed hc arr hs.safe hs.pc
    (hs.reg _ _ (by unfold lexIn across limitRegs lowDigits;cases a <;> rfl))
    (hs.reg _ _ (by unfold lexIn across limitRegs lowDigits;cases a <;> rfl))
  have kept : Kept a.lex.base s z := fun r hr w hw => (fr.frame r hr).trans hw
  have rest : Scalar.holds z (p.across x y a) := by
    apply hs.save kept
    · unfold across limitRegs lateRegs contractWords lowDigits
      rw [e]
      cases a <;> rfl
    · unfold lexIn across limitRegs lateRegs contractWords lowDigits
      rw [e]
      cases a
      · exact kept% 23
      · exact kept% 24
  cases Lex.compareWords (by rw [a.size];exact b.ticket_lt)
      (by rw [a.size];exact Cutoff.cutoff_lt _ _) res with
  | same eq pc _ =>
    rw [decide_eq_false (not_lt.mpr eq.ge)]
    cases a with
    | upper => exact ⟨_,path,(Live.refl safe).cut pc rest⟩
    | lower =>
      have out : Live z (point Side.lower.lex.equal (p.across x y .lower)) :=
        (Live.refl safe).cut pc rest
      unfold across limitRegs lateRegs contractWords lowDigits at out
      unfold compared endPoint contractWords
      rw [e] at out ⊢
      exact ⟨_,path,(Live.refl safe).cut pc (out.holds (kept% 13))⟩
  | @diff m n pc hu hv lu rv _ lt =>
    rw [← show decide (m < n) = decide (d.ticket < p.value x y a) from Bool.eq_iff_iff.mpr (by simp [lt])]
    obtain ⟨w,q,hw⟩ := (ordering e heap M x y a hu hv).receive
      ((Live.refl safe).cut pc ⟨lu,rv,rest⟩) M
    exact ⟨_,path.pureEnd q,hw⟩
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
