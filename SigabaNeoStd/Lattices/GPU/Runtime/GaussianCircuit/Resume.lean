import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Read

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i n : ℕ} {c : Cursor} {s : State}

def width (s : State) := if s.frac then 1 else length (s.index-1)

def widthGates (z : Registers C) :=
  mux z.frac (lit 1) (bitLength (z.index.sub (lit 1)) 64)

theorem width_eq (z : Registers C) (r : C.Input) (l : z.index.read r < B) :
    (widthGates z).read r = width (z.view r) := by
  rw [widthGates,read_mux,read_lit,read_bitLength _ _ _ (by rw [read_sub,read_lit];omega),
    read_sub,read_lit]
  rfl

theorem width_le (s : State) (l : s.index < B) : width s ≤ 64 := by
  unfold width
  split
  · decide
  · exact length_lt (by omega)

private theorem stateIf (p : Prop) [Decidable p] (s t : State) :
    (if p then stateBits s else stateBits t) = stateBits (if p then s else t) := by
  split <;> rfl

private def unitGates (m : Mode) (k : NatWire C) (z : Fetch C) :=
  match m with
  | .count => Word.choose (z.value.eq (lit 0))
      (Registers.stop {z with value := k}).pack
      (Registers.ask (lit 2) (k.add (lit 1)) z.cur).pack
  | _ => Word.choose (z.value.eq (lit 0)) (Registers.stop z).pack
      (Word.choose (k.eq (lit 1))
        (Registers.stop ⟨lit 1,z.cur,.lit true⟩).pack
        (Registers.ask (lit 2) (k.sub (lit 1)) z.cur).pack)

private theorem unit_eq (m : Mode) (k : NatWire C) (z : Fetch C) (r : C.Input) :
    (unitGates m k z).bits r = stateBits (afterUnit m (k.read r) (z.view r)) := by
  cases m <;> simp only [unitGates,Word.bits_choose,Registers.pack_eq,stop_view,ask_view,
    NatWire.test_eq,read_lit,decide_eq_true_eq,read_add,read_sub,afterUnit,
    Fetch.view,Flag.test_lit,stateIf] <;> rfl

private def fractionResult (n k : NatWire C) (p : Fetch C) :=
  Word.choose (p.value.eq (lit 0))
    (Registers.stop {p with value := n.clip 1}).pack
    (Word.choose p.ok (Registers.ask (n.add (lit 1)) k p.cur).pack
      (Registers.stop ⟨lit 0,p.cur,.lit false⟩).pack)

private theorem fractionResult_eq (n k : NatWire C) (p : Fetch C) (r : C.Input) :
    (fractionResult n k p).bits r =
      stateBits (afterFraction (n.read r) (k.read r) (p.view r)) := by
  simp only [fractionResult,Word.bits_choose,Registers.pack_eq,stop_view,ask_view,
    NatWire.test_eq,read_lit,decide_eq_true_eq,read_add,read_clip,pow_one,afterFraction,
    Fetch.view,Flag.test_lit,stateIf]; rfl

private def belowGates (m : Mode) (n k : NatWire C) (z : Fetch C) :=
  match m with
  | .bounded => (Registers.stop z).pack
  | .fraction => Word.choose (z.value.eq (lit 0)).inv
      (Registers.stop {z with value := n.clip 1}).pack
      (Registers.compareAt n k k z.cur z.ok).pack
  | _ => Word.choose (z.value.eq (lit 0)).inv
      (unitGates m k {z with value := n.clip 1})
      (Word.choose z.ok (Registers.ask (n.add (lit 1)) k z.cur).pack
        (unitGates m k ⟨lit 0,z.cur,.lit false⟩))

private theorem below_eq (m : Mode) (n k : NatWire C) (z : Fetch C) (r : C.Input) :
    (belowGates m n k z).bits r =
      stateBits (afterBelow m (n.read r) (k.read r) (z.view r)) := by
  cases m <;> simp only [belowGates,Word.bits_choose,Registers.pack_eq,stop_view,ask_view,
    compare_view,Flag.test_inv,← decide_not,NatWire.test_eq,read_lit,decide_eq_true_eq,read_add,
    read_clip,pow_one,afterBelow,Fetch.view,Flag.test_lit,unit_eq,ne_eq,stateIf] <;> rfl

def resumeTrial (m : Mode) (n k : ℕ) (r : Draw) :=
  if r.ok && decide (n ≤ r.value) then ask n k r.cur else afterBelow m n k r

def resumeFraction (d n k a : ℕ) (c : Cursor) (ok : Bool) (r : Draw) :=
  if !ok || decide (a = 0) then afterFraction n k ⟨0,c,ok⟩
  else
    let b := decide (d ≤ 2*a)
    if r.value = b.toNat then compareAt n k (if b then 2*a-d else 2*a) r.cur r.ok
    else afterFraction n k ⟨b.toNat,r.cur,r.ok⟩

private def trialGates (m : Mode) (n k : NatWire C) (z : Fetch C) :=
  Word.choose (z.ok.and (z.value.lt n).inv) (Registers.ask n k z.cur).pack (belowGates m n k z)

private theorem trial_eq (m : Mode) (n k : NatWire C) (z : Fetch C) (r : C.Input) :
    (trialGates m n k z).bits r =
      stateBits (resumeTrial m (n.read r) (k.read r) (z.view r)) := by
  simp only [trialGates,Word.bits_choose,Flag.test_and,Flag.test_inv,test_lt,← decide_not,
    not_lt,Registers.pack_eq,ask_view,below_eq,resumeTrial,Fetch.view,stateIf]; rfl

private def fractionGates (d : ℕ) (s : Registers C) (z : Fetch C) :=
  let n := s.index
  let k := s.result.value
  let p := s.rem.shl 1
  let b := (p.lt (lit d)).inv
  Word.choose (s.result.ok.inv.or (s.rem.eq (lit 0)))
    (fractionResult n k {s.result with value := lit 0})
    (Word.choose (z.value.eq (bit b))
      (Registers.compareAt n k (mux b (p.sub (lit d)) p) z.cur z.ok).pack
      (fractionResult n k {z with value := bit b}))

private theorem fraction_eq (d : ℕ) (s : Registers C) (z : Fetch C) (r : C.Input) :
    (fractionGates d s z).bits r =
      stateBits (resumeFraction d (s.index.read r) (s.result.value.read r) (s.rem.read r)
        (s.result.cur.view r) (s.result.ok.test r) (z.view r)) := by
  simp only [fractionGates,Word.bits_choose,Flag.test_or,Flag.test_inv,test_lt,
    NatWire.test_eq,read_lit,read_bit,read_shl,pow_one,Nat.mul_comm (s.rem.read r),
    read_sub,read_mux,← decide_not,not_lt,Registers.pack_eq,compare_view,fractionResult_eq,
    resumeFraction,apply_ite stateBits,Fetch.view,decide_eq_true_eq]

def resume (d : ℕ) (m : Mode) (s : State) (z : Draw) :=
  if s.index = 0 then s
  else if s.frac then resumeFraction d s.index s.value s.rem s.cur s.ok z
  else resumeTrial m s.index s.value z

theorem resume_eq (v : Input) (i : ℕ) (m : Mode) (s : State) :
    resume v.denom m s (v.read i s.cur (width s)) = tick v i m s := by
  rw [resume,tick]
  split
  · rfl
  split
  · rw [width,ite_eq_left ‹_›]; rfl
  · rw [width,ite_eq_right ‹_›,trial]
    split
    · rename_i one
      have z : v.read i s.cur 0 = ⟨0,s.cur,true⟩ := by
        simp [Input.read,Cursor.take,Cursor.after,Nat.mod_one]
      rw [one,Nat.sub_self,show length 0 = 0 by rfl,z]
      rfl
    · rfl

def resumeGates (d : ℕ) (m : Mode) (s : Registers C) (z : Fetch C) :=
  Word.choose (s.index.eq (lit 0)) s.pack
    (match m with
    | .fraction => Word.choose s.frac (fractionGates d s z) (trialGates m s.index s.result.value z)
    | _ => trialGates m s.index s.result.value z)

def Compatible (m : Mode) (s : State) := s.frac = true → m = .fraction

theorem resumeGates_eq (d : ℕ) (m : Mode) (s : Registers C) (z : Fetch C) (r : C.Input)
    (ok : Compatible m (s.view r)) :
    (resumeGates d m s z).bits r = stateBits (resume d m (s.view r) (z.view r)) := by
  have compat : s.frac.test r = true → m = .fraction := ok
  cases m <;> cases e : s.frac.test r <;>
    simp only [resumeGates,Word.bits_choose,NatWire.test_eq,read_lit,decide_eq_true_eq,
      Registers.pack_eq,fraction_eq,trial_eq,resume,apply_ite stateBits,Registers.view,e,
      Bool.false_eq_true,ite_false,ite_true] <;> cases compat e

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
