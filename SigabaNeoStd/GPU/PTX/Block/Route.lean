import SigabaNeoStd.GPU.PTX.Block.Check

/-!
# Scalar execution across basic blocks

A route specifies the size of each straight-line block, the memory facts
to use in it and the branch directions. Every fetch and predicate is checked
against the launch. A route may stop at a loop boundary or an exchange.
-/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

inductive Route where
  | stop
  | block (n : ℕ) (loads : List Access) (k : Route)
  | branch (taken : Bool) (k : Route)
  | exit

def follow (e : Env Reg Loc) (C : List PInstr) (R W : Loc → Prop) (post : Post) :
    Route → Post
  | .stop => post
  | .block n a k => fun m v =>
    check e R W (follow e C R W post k) ((C.drop v.pc).take n) a m v
  | .branch b k => fun m v => match C[v.pc]? with
    | some (g,.bra dst) => g.eval e v = some b ∧ follow e C R W post k m (jump v b dst)
    | _ => False
  | .exit => fun m v => C[v.pc]? = some (none,.exit) ∧ post m {v with pc := C.length}

variable {T : Type} {P : Machine T} {t : T} {s v : Thread} {R W : Loc → Prop}
  {M N : Mem} {C : List PInstr} {path : Route} {post : Post}

theorem follow_sound (h : Live s v) (code : (P.env t).code = C)
    (work : follow (P.env t) C R W post path M v) : Reaches P t R W M s post := by
  induction path generalizing M s v with
  | stop => exact ⟨_,_,_,.refl,h,work⟩
  | block n a k ih =>
    have first : (C.drop v.pc).take n <+: (P.env t).code.drop v.pc := by
      rw [code]
      exact List.take_prefix _ _
    exact (check_sound (a:=a) (stop:=follow (P.env t) C R W post k) h first work).thenDo
      (fun _ _ _ live more => ih live more)
  | branch b k ih =>
    simp only [follow] at work
    split at work
    · rename_i g dst line
      have line' : (P.env t).code[s.pc]? = some (g,.bra dst) := by rw [h.pc,code,line]
      obtain ⟨m,z,q,rest,out,done⟩ := ih (h.branch b dst) work.2
      exact ⟨_,_,_,(branch_step h.safe line' (h.guard work.1)).trans rest,out,done⟩
    · contradiction
  | exit =>
    change C[v.pc]? = some (none,.exit) ∧ _ at work
    have line : (P.env t).code[s.pc]? = some (none,.exit) := by rw [h.pc,code,work.1]
    have end' := h.jump (P.env t).code.length
    rw [code] at end'
    exact ⟨_,_,_,.exit h.safe line,by rw [code]; exact end',work.2⟩

def Retired (P : Machine T) (t : T) (R W : Loc → Prop) (M : Mem) (s : Thread)
    (N : Mem) : Prop :=
  ∃ z, Segment P t R W M s N z ∧ z.pc = (P.env t).code.length ∧ z.fault = false

theorem retire (h : Live s v) (code : (P.env t).code = C)
    (work : follow (P.env t) C R W (fun m z => m = N ∧ z.pc = C.length) path M v) :
    Retired P t R W M s N := by
  obtain ⟨_,z,q,go,live,rfl,end'⟩ := follow_sound h code work
  exact ⟨z,go,live.pc.trans (end'.trans (congrArg List.length code.symm)),live.safe⟩

end PtxSym.Block.Scalar
