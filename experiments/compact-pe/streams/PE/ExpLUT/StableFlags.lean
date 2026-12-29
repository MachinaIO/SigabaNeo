import PE.ExpLUT.StableComponent
import PE.ExpLUT.StreamRoute

/-! # Canonical controls for whole-word routing -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

open Dim EncRun.Blocks EncRun.Blocks.StreamRoute

variable {D : Dims} {u : Bool} {K : ℕ}

def flag (D : Dims) (u : Bool) : ZMod D.q := if u then -1 else 1

theorem flag_true (D : Dims) : (flag D true).val = 2^D.K-2 := by
  have h := D.one_lt_q
  have val : flag D true = (↑(D.q-1) : ZMod D.q) := by
    have eq : (↑(D.q-1) : ZMod D.q) = -1 := by
      rw [Nat.cast_sub h.le,Nat.cast_one,ZMod.natCast_self,zero_sub]
    exact eq.symm
  rw [val,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem flag_false (D : Dims) : (flag D false).val = 1 := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  exact ZMod.val_one _

theorem rail (D : Dims) (u : Bool) {i : ℕ} (hi : i < D.K) :
    ((flag D u).val.testBit i ^^ (1 : ℕ).testBit i) = u := by
  cases u with
  | false => rw [flag_false]; simp
  | true =>
    rw [flag_true]
    have pos := D.K_pos
    have split : 2^D.K = 2^(D.K-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel pos]
    have low := Nat.two_pow_pos (D.K-1)
    cases i with
    | zero => simp only [Nat.testBit_zero,show (2^D.K-2)%2 = 0 by omega]; rfl
    | succ j =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one,
        show (2^D.K-2)/2 = 2^(D.K-1)-1 by omega,
        Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
      simp

def tag (D : Dims) (u : Bool) : List Target :=
  (Component.bitsBE D.K (flag D u).val).zip (Component.bitsBE D.K 1)

def Uniform (t : List Target) (u : Bool) :=
  ∀ a ∈ t, (a.1 ^^ a.2) = u

theorem tag_length (D : Dims) (u : Bool) : (tag D u).length = D.K := by
  simp [tag,Component.length_bitsBE]

theorem tag_uniform (D : Dims) (u : Bool) : Uniform (tag D u) u := by
  unfold tag Component.bitsBE
  rw [← List.map_reverse,← List.map_reverse,List.zip_map']
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact rail D u (by simpa using hi)

def attach (ts : List Target) (xs : Word) : List Source :=
  List.zipWith (fun t x => (t.1,t.2,x)) ts xs

theorem attach_zip (a b x : Word) : attach (a.zip b) x = a.zip (b.zip x) := by
  induction a generalizing b x with
  | nil => rfl
  | cons a l ih =>
    cases b with
    | nil => rfl
    | cons b t =>
      cases x with
      | nil => rfl
      | cons x r => simp [attach] at ih ⊢; exact ih _ _

theorem gather_append (a b : List Source) : gather (a++b) = gather a ++ gather b := by
  induction a with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨i,j,x⟩ := v
    simp only [List.cons_append,gather,ih]
    split <;> rfl

theorem gather_uniform {t : List Target} {x : Word} (hu : Uniform t u)
    (h : t.length = x.length) : gather (attach t x) = if u then x else [] := by
  induction t generalizing x with
  | nil =>
    have : x = [] := List.length_eq_zero_iff.mp h.symm
    subst x
    simp [attach,gather]
  | cons v t ih =>
    obtain ⟨a,b⟩ := v
    cases x with
    | nil => simp at h
    | cons x l =>
      have e : (a ^^ b) = u := hu (a,b) (by simp)
      have rest := ih (fun z hz => hu _ (List.mem_cons_of_mem _ hz)) (x := l) (by simpa using h)
      change gather ((a,b,x)::attach t l) = _
      rw [gather,e,rest]
      split <;> rfl

theorem scatter_true {t : List Target} (h : Uniform t true) (d : List Target) (x : Word) :
    scatter (t ++ d) x = takeD t.length x ++ scatter d (x.drop t.length) := by
  induction t generalizing x with
  | nil => simp [takeD]
  | cons v t ih =>
    obtain ⟨a,b⟩ := v
    have e : (a ^^ b) = true := h (a,b) (by simp)
    rw [List.cons_append,scatter,e,ite_eq_left rfl,List.length_cons,ih
      (fun z hz => h _ (List.mem_cons_of_mem _ hz))]
    cases x <;> simp [takeD,hd]

theorem scatter_false {t : List Target} (h : Uniform t false) (d : List Target) (x : Word) :
    scatter (t ++ d) x = List.replicate t.length false ++ scatter d x := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    obtain ⟨a,b⟩ := v
    have e : (a ^^ b) = false := h (a,b) (by simp)
    rw [List.cons_append,scatter,e,ite_eq_right (by decide),List.length_cons,
      ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)),List.replicate_succ]
    rfl

end AdvancedCryptography.ExpLUT.Arch.StableRoute
