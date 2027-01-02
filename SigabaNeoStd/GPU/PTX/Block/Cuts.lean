import SigabaNeoStd.GPU.PTX.Block.Route

/-! # Composition of checked paths at control-flow joins

A cut records only the registers read before their next assignment.
This lets both arms of a branch reuse the same continuation. -/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- A numeral in a path certificate expands to that many ALU arity and
definedness proofs. Loads, stores and tests retain their individual facts. -/
scoped macro "path%[" args:term,* "]" : term => do
  let mut fields := #[]
  for a in args.getElems do
    if let some count := a.raw.isNatLit? then
      let step ← `(⟨rfl,rfl⟩)
      fields := fields ++ Array.replicate count step
    else
      fields := fields.push a
  `(⟨$fields,*⟩)

abbrev Bindings := List (Reg × ℕ)

def readReg (r : Reg) : Bindings → Option ℕ
  | [] => none
  | (k,x)::rs => if r = k then some x else readReg r rs

def point (pc : ℕ) (rs : Bindings) : Thread := {pc,regs:=fun r => readReg r rs}

def holds (v : Thread) : Bindings → Prop
  | [] => True
  | (k,x)::rs => v.regs k = some x ∧ holds v rs

variable {T : Type} {P : Machine T} {t : T} {s v z : Thread} {R W : Loc → Prop}
  {M N L : Mem} {pc : ℕ} {rs : Bindings} {C : List PInstr} {path : Route}

theorem Live.cut (h : Live s v) (code : v.pc = pc) (data : holds v rs) :
    Live s (point pc rs) := by
  refine ⟨h.pc.trans code,h.safe,fun r n hr => h.reg r n ?_⟩
  change readReg r rs = some n at hr
  induction rs with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨k,x⟩ := pair
    rw [readReg] at hr
    change v.regs k = _ ∧ _ at data
    split at hr
    · rename_i eq
      rw [eq,data.1,hr]
    · exact ih data.2 hr

def Through (P : Machine T) (t : T) (R W : Loc → Prop) (M : Mem) (v : Thread)
    (N : Mem) (z : Thread) :=
  ∀ s, Live s v → ∃ w, Segment P t R W M s N w ∧ Live w z

theorem through (code : (P.env t).code = C)
    (work : follow (P.env t) C R W (fun m w => m = N ∧ w.pc = pc ∧ holds w rs) path M v) :
    Through P t R W M v N (point pc rs) := by
  intro s h
  obtain ⟨_,w,_,seg,live,rfl,e,regs⟩ := follow_sound h code work
  exact ⟨w,seg,live.cut e regs⟩

theorem Through.chain (h : Through P t R W M v N z) {u : Thread}
    (k : Through P t R W N z L u) : Through P t R W M v L u := by
  intro s live
  obtain ⟨_,first,e⟩ := h _ live
  obtain ⟨w,second,q⟩ := k _ e
  exact ⟨w,first.trans second,q⟩

theorem Through.retire (h : Through P t R W M v N z) (live : Live s v)
    (code : (P.env t).code = C)
    (work : follow (P.env t) C R W (fun m w => m = L ∧ w.pc = C.length) path N z) :
    Retired P t R W M s L := by
  obtain ⟨_,first,e⟩ := h _ live
  obtain ⟨w,second,pc,ok⟩ := Scalar.retire e code work
  exact ⟨w,first.trans second,pc,ok⟩

theorem Through.thenRetire (h : Through P t R W M v N z) (live : Live s v)
    (k : ∀ w, Live w z → Retired P t R W N w L) : Retired P t R W M s L := by
  obtain ⟨_,first,e⟩ := h _ live
  obtain ⟨w,second,pc,ok⟩ := k _ e
  exact ⟨w,first.trans second,pc,ok⟩

end PtxSym.Block.Scalar
