import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionReturn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffDecisionRefill

/-! # Exact upper and lower cutoff calls on a tied refill -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 11000000


inductive Side where
  | upper
  | lower

def Side.call : Side → Cutoff.Call
  | .upper => Cutoff.upperCall
  | .lower => Cutoff.lowerCall

def Side.slot : Side → ℕ
  | .upper => 49
  | .lower => 55

def Side.lex : Side → Lex.Site
  | .upper => Lex.refillUpper
  | .lower => Lex.refillLower

theorem Side.size (a : Side) : a.lex.size = 6 := by cases a <;> rfl

theorem Side.listing (a : Side) : a.call.Listing decision_refill_kernel.body := by
  cases a
  · exact Cutoff.upper_call
  · exact Cutoff.lower_call

theorem Side.listed (a : Side) : Lex.Code a.lex decision_refill_kernel.body := by
  cases a
  · exact Lex.refillUpper_code
  · exact Lex.refillLower_code

namespace Plan
variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ} {a : Side}

def threshold (p : Plan) (x y : ℕ) (a : Side) :=
  match a with
  | .upper => p.hiBound x y
  | .lower => p.lower x

def value (p : Plan) (x y : ℕ) (a : Side) := Fixed.cutoff (p.threshold x y a) 0

def lateRegs (p : Plan) (y : ℕ) :=
  p.contractWords y ++ [(4,p.work),(13,262216),(33,1835072),(559,(p.work+68)%2^64)]

def limitRegs (p : Plan) (x y : ℕ) :=
  p.lowDigits x ++ [(8,1835180),(9,1835204),(10,1835228)] ++ p.lateRegs y

def across (p : Plan) (x y : ℕ) : Side → Bindings
  | .upper => p.limitRegs x y
  | .lower => (1365,0)::p.limitRegs x y

def callIn (p : Plan) (x y : ℕ) (a : Side) := point a.call.first
  ((match a with
    | .upper => p.highDigits x y ++ [(1307,Fixed.word (p.hiBound x y) 7)]
    | .lower => []) ++ p.across x y a)

def callOut (p : Plan) (x y : ℕ) (a : Side) := point (a.call.copyPc+48)
  (((List.range 6).map fun i => (a.call.outReg i,Fixed.word (p.value x y a) i)) ++
    p.across x y a)

def lexIn (p : Plan) (x y : ℕ) (a : Side) := point a.lex.pc (p.across x y a)

theorem side_room (e : p.mode = .refill) (a : Side) :
    a.slot + 6 ≤ p.mode.frameSpace.words := by
  rw [p.space e];cases a <;> decide

private theorem keepCall {f : Cutoff.Call} {s z : Thread} {rs : Bindings}
    (frame : f.Frame s z)
    (low : rs.all (fun i => decide (i.1 < f.site.base ∧ f.cc ≠ some i.1)) = true)
    (h : Scalar.holds s rs) : Scalar.holds z rs := by
  induction rs with
  | nil => trivial
  | cons a _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at low
    obtain ⟨lt,ne⟩ := of_decide_eq_true low.1
    exact ⟨(frame _ lt ne).trans h.1,ih low.2 h.2⟩

theorem runCutoff (e : p.mode = .refill) (a : Side) (heap : List Alloc) (M : Mem)
    (x y : ℕ) (s : Thread) (hs : Live s (p.callIn x y a)) :
    Choice.Path (p.prog heap) lead p.readSet M M (fun z => Live z (p.callOut x y a)) s blank := by
  have hc := (p.device heap).code lead
  rw [e] at hc
  have input : a.call.Input s (p.threshold x y a) 0 := by
    refine ⟨hs.safe,hs.pc,?_,by cases a <;> rfl⟩
    intro i hi
    apply hs.reg
    unfold callIn across limitRegs lateRegs contractWords lowDigits highDigits
    rw [e]
    cases a <;> interval_cases i <;> rfl
  refine (Cutoff.Call.run a.listing hc (by decide) input).map ?_
  rintro z ⟨safe,pc,regs,out⟩
  refine (Live.refl safe).cut pc (Scalar.holds.append ?_ (keepCall regs ?_ (hs.holds ?_)))
  · exact ⟨out 0 (by decide),out 1 (by decide),out 2 (by decide),out 3 (by decide),
      out 4 (by decide),out 5 (by decide),True.intro⟩
  · unfold across limitRegs lateRegs contractWords lowDigits
    rw [e]
    cases a <;> rfl
  · unfold callIn across limitRegs lateRegs contractWords lowDigits highDigits
    rw [e]
    cases a
    · exact kept% 23
    · exact kept% 24

theorem keepCutoff (e : p.mode = .refill) (a : Side) (heap : List Alloc) (M : Mem)
    (x y : ℕ) :
    Moves (p.prog heap) lead p.readSet (p.strip a.slot 6) M
      (p.fill M a.slot 6 (p.value x y a)) (p.callOut x y a) (p.lexIn x y a) := by
  have hc := (p.device heap).code lead
  rw [e] at hc
  have dst := p.filled M a.slot 6 (p.value x y a)
  have put (i : ℕ) (hi : i < 6) :=
    dst.store (p.localMemory heap lead) (side_room e a) hi
      (Nat.mod_eq_of_lt (Fixed.word_lt (p.value x y a) i))
  unfold callOut lexIn across limitRegs lateRegs contractWords lowDigits
  rw [e]
  cases a with
  | upper =>
    refine moves (path:=.send (p.cell 49) false
        (.send (p.cell 50) false
        (.send (p.cell 51) false
        (.send (p.cell 52) false
        (.send (p.cell 53) false
        (.send (p.cell 54) false .stop)))))) hc (fun _ => Iff.rfl) ?_
    exact path%[put 0 (by decide),True.intro,put 1 (by decide),True.intro,put 2 (by decide),True.intro,put 3 (by decide),
      True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,rfl,kept% 23]
  | lower =>
    refine moves (path:=.send (p.cell 55) false
        (.send (p.cell 56) false
        (.send (p.cell 57) false
        (.send (p.cell 58) false
        (.send (p.cell 59) false
        (.send (p.cell 60) false .stop)))))) hc (fun _ => Iff.rfl) ?_
    exact path%[put 0 (by decide),True.intro,put 1 (by decide),True.intro,put 2 (by decide),True.intro,put 3 (by decide),
      True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,rfl,kept% 24]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
