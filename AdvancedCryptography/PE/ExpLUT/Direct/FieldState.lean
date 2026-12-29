import PE.ExpLUT.Impl.WordsFieldSpec
import SigabaNeoStd.Circuit.Direct.Arrays

/-! The reference parser retains the requested field. Hardware keeps just its
start and end positions. Prove the invariant connecting these descriptions. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Frames
open FieldSpec

structure State where
  p : Ps
  first : Nat
  last : Nat

def start : State := ⟨⟨false,false,0,[]⟩,0,0⟩

def next (j i : Nat) (s : State) (b : Bool) : State where
  p := pstep j s.p b
  first := if ¬ s.p.d ∧ ¬ b ∧ s.p.t+1 = j then i+1 else s.first
  last := if ¬ s.p.d ∧ ¬ b ∧ s.p.t = j then i else s.last

structure Good (j : Nat) (bs : List Bool) (s : State) : Prop where
  count : s.p.t ≤ bs.length
  first : s.first ≤ bs.length
  last : s.last ≤ bs.length
  zero : j = 0 → s.first = 0
  future : s.p.t < j → s.p.f.length = 0
  current : s.p.t = j → s.first+2*s.p.f.length+s.p.d.toNat = bs.length
  complete : j < s.p.t → s.first+2*s.p.f.length = s.last
  data : ∀ l < s.p.f.length, s.first+2*l+1 < bs.length ∧
    stream bs (s.first+2*l+1) = stream s.p.f l

variable {j i : Nat} {s : State} {bs : List Bool}

theorem Good.start (j : Nat) : Good j [] Frames.start := by
  constructor <;> simp [Frames.start]

private theorem snoc (bs : List Bool) (b : Bool) :
    stream (bs ++ [b]) bs.length = b := by simp [stream,List.getD]

private theorem keep (b : Bool) (hi : i < bs.length) :
    stream (bs ++ [b]) i = stream bs i := by rw [stream_append,append_left hi]

theorem Good.next (h : Good j bs s) (b : Bool) :
    Good j (bs ++ [b]) (Frames.next j bs.length s b) := by
  rcases h with ⟨cnt,first,last,zero,future,cur,done,data⟩
  by_cases hd : s.p.d
  · by_cases he : s.p.t = j
    · have endpos := cur he
      simp only [hd,Bool.toNat_true] at endpos
      constructor
      · simp [Frames.next,pstep,hd];omega
      · simp [Frames.next,hd];omega
      · simp [Frames.next,hd];omega
      · simpa [Frames.next,hd] using zero
      · simp [Frames.next,pstep,hd,he]
      · simp [Frames.next,pstep,hd,he];omega
      · simp [Frames.next,pstep,hd,he]
      · intro l hl
        simp [Frames.next,pstep,hd,he] at hl ⊢
        by_cases hlt : l < s.p.f.length
        · obtain ⟨hlt',hp⟩ := data l hlt
          exact ⟨by omega,by rw [keep b hlt',keep b hlt,hp]⟩
        · rw [show l = s.p.f.length by omega,endpos,snoc,snoc]
          exact ⟨by omega,rfl⟩
    · constructor
      · simp [Frames.next,pstep,hd];omega
      · simp [Frames.next,hd];omega
      · simp [Frames.next,hd];omega
      · simpa [Frames.next,hd] using zero
      · simpa [Frames.next,pstep,hd,he] using future
      · simp [Frames.next,pstep,hd,he]
      · simpa [Frames.next,pstep,hd,he] using done
      · simp only [Frames.next,pstep,hd,he,ite_true,ite_false,not_true_eq_false,
          false_and,List.length_append,List.length_singleton]
        intro l hl
        obtain ⟨hlt,hp⟩ := data l hl
        exact ⟨by omega,(keep b hlt).trans hp⟩
  · have hd' := Bool.eq_false_iff.mpr hd
    cases b
    · simp only [hd',Bool.toNat_false] at cur
      constructor
      · simp [Frames.next,pstep,hd'];omega
      · simp [Frames.next,hd'];split <;> omega
      · simp [Frames.next,hd'];split <;> omega
      · simp [Frames.next,hd'];intro h;split <;> omega
      · simp [Frames.next,pstep,hd'];intro h;exact List.eq_nil_of_length_eq_zero (future (by omega))
      · simp [Frames.next,pstep,hd']
        intro he
        simp [he,future (by omega)]
      · simp [Frames.next,pstep,hd']
        intro h
        split_ifs <;> omega
      · simp only [Frames.next,pstep,hd',Bool.false_eq_true,ite_false,not_false_eq_true,
          true_and,List.length_append,List.length_singleton]
        intro l hl
        have ne : s.p.t+1 ≠ j := by omega
        rw [ite_eq_right ne]
        obtain ⟨hlt,hp⟩ := data l hl
        exact ⟨by omega,(keep false hlt).trans hp⟩
    · constructor
      · simp [Frames.next,pstep,hd'];omega
      · simp [Frames.next,hd'];omega
      · simp [Frames.next,hd'];omega
      · simpa [Frames.next] using zero
      · simpa [Frames.next,pstep,hd'] using future
      · simpa [Frames.next,pstep,hd'] using cur
      · simpa [Frames.next,pstep,hd'] using done
      · simp [Frames.next,pstep,hd']
        intro l hl
        obtain ⟨hlt,hp⟩ := data l hl
        exact ⟨by omega,(keep true hlt).trans hp⟩

def scan (j : Nat) (bs : List Bool) :=
  bs.foldl (fun (z : Nat × State) b => (z.1+1,Frames.next j z.1 z.2 b)) (0,start)

def state (j : Nat) (bs : List Bool) := (scan j bs).2

@[simp] theorem state_nil (j : Nat) : state j [] = start := rfl

theorem state_snoc (j : Nat) (bs : List Bool) (b : Bool) :
    state j (bs ++ [b]) = Frames.next j bs.length (state j bs) b := by
  have e : (scan j bs).1 = bs.length := by
    induction bs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs b ih => simp [scan,List.foldl_append] at ih ⊢;exact ih
  simp only [state,scan,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrArg (fun n => Frames.next j n (state j bs) b) e

theorem state_good (j : Nat) (bs : List Bool) : Good j bs (state j bs) := by
  induction bs using List.reverseRecOn with
  | nil => exact Good.start j
  | append_singleton xs b ih => rw [state_snoc];exact ih.next b

theorem field_state (n j m exact : Nat) (bs : List Bool) :
    field? n j m exact bs =
      (let p := (state j bs).p
       if (!p.d && !p.o && decide (p.t = n) && decide (j < n) && lenOk m exact p.f) = true
       then some p.f else none) := by
  have h : (state j bs).p = bs.foldl (pstep j) ⟨false,false,0,[]⟩ := by
    induction bs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs b ih =>
      rw [state_snoc,List.foldl_append,← ih]
      rfl
  rw [field?_eq,h]

end Frames

end AdvancedCryptography.ExpLUT.Arch.NAND
