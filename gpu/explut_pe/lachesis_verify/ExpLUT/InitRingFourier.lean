import ExpLUT.InitRingHom
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier

def scramble (i : Nat) := 8*(i%2)+4*(i/2%2)+2*(i/4%2)+i/8%2
def freq (h i : Nat) := 1 + 2*scramble (i/h*h)

def path (h i j : Nat) : Option Nat :=
  if i%h = j%h then some (freq h i*j%32) else none

def link (h i : Nat) (x y : Option Nat) : Option Nat :=
  let e := i%h*(16/h)
  match x,y with
  | none, none => none
  | some a, none => some (if i%(2*h) < h then a else (a+e)%32)
  | none, some b => some (if i%(2*h) < h then b else (b+16+e)%32)
  | some _,some _ => some 100

def off (h i : Nat) := i/(2*h)*(2*h)+i%h

def stepOK (h i j : Nat) :=
  let l := path (2*h) (off h i) j
  let r := path (2*h) (off h i+h) j
  (l = none ∨ r = none) ∧ path h i j = link h i l r

instance : Decidable (stepOK h i j) := by unfold stepOK;dsimp only;infer_instance

theorem routing {h i j : Nat} (hh : h ∈ [1,2,4,8]) (hi : i < 16) (hj : j < 16) :
    stepOK h i j := by
  have all : ∀ h ∈ [1,2,4,8], ∀ i j : Fin 16, stepOK h i.val j.val := by decide +kernel
  exact all h hh ⟨i,hi⟩ ⟨j,hj⟩

variable {q : Nat} {z s : ZMod q}

def arithmetic (z s : ZMod q) : Ops (ZMod q) where
  zero := 0
  plus _ x y := x+y
  minus _ x y := x-y
  point _ x y := x*y
  twist _ j x := x*z^j
  scale _ x := x*s
  drop _ _ _ _ := 0

def coef (z : ZMod q) (x : Option Nat) := x.elim 0 (fun k => z^k)

theorem period (hz : z^16 = -1) : z^32 = 1 := by
  rw [show (32 : Nat) = 16+16 from rfl,pow_add,hz];ring

theorem modpow (hz : z^16 = -1) (k : Nat) : z^(k%32) = z^k := by
  conv => rhs; rw [← Nat.mod_add_div k 32,pow_add,pow_mul,period hz,one_pow,mul_one]

theorem butterfly (hz : z^16 = -1) {h i j : Nat} (hh : h ∈ [1,2,4,8])
    (hi : i < 16) (hj : j < 16) :
    let x := coef z (path (2*h) (off h i) j)
    let y := coef z (path (2*h) (off h i+h) j)
    coef z (path h i j) =
      if i%(2*h) < h then x+y else (x-y)*z^(i%h*(16/h)) := by
  obtain ⟨sep,eq⟩ := routing hh hi hj
  dsimp only
  rw [eq]
  generalize path (2*h) (off h i) j = l at *
  generalize path (2*h) (off h i+h) j = r at *
  cases l <;> cases r <;> simp only [coef,link,Option.elim] at *
  all_goals try (rcases sep with h|h <;> cases h <;> done)
  all_goals split <;> try simp only [modpow hz,pow_add,hz]
  all_goals ring

def expansion (z : ZMod q) (v : Vec (ZMod q)) (h i : Nat) :=
  ∑ j ∈ Finset.range 16, v j * coef z (path h i j)

theorem expansion_step (hz : z^16 = -1) {h : Nat} (hh : h ∈ [1,2,4,8])
    {v w : Vec (ZMod q)} (t : Nat) (hw : ∀ i < 16, w i = expansion z v (2*h) i)
    (i : Nat) (hi : i < 16) :
    (arithmetic z s).level t false h w i = expansion z v h i := by
  have bound : off h i+h < 16 := by
    unfold off;simp at hh;rcases hh with rfl|rfl|rfl|rfl <;> omega
  simp only [Ops.level,memo_eq,Bool.false_eq_true,ite_false,arithmetic]
  rw [← show off h i = i/(2*h)*(2*h)+i%h by rfl,hw (off h i) (by omega),hw _ bound]
  unfold expansion
  split
  next low =>
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [butterfly hz hh hi (Finset.mem_range.mp hj)]
    simp only [low,ite_true,mul_add]
  next high =>
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [butterfly hz hh hi (Finset.mem_range.mp hj)]
    rw [ite_eq_right high];ring

def evaluate (v : Vec (ZMod q)) (u : ZMod q) := ∑ j ∈ Finset.range 16, v j * u^j

theorem forward (hz : z^16 = -1) (t : Nat) (v : Vec (ZMod q)) (i : Nat) (hi : i < 16) :
    (arithmetic z s).forward t v i = evaluate v (z^(freq 1 i)) := by
  have init : ∀ i < 16, (memo 16 fun j => v j*z^j) i = expansion z v 16 i := by
    intro k hk
    rw [memo_eq,expansion,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp [path,coef,freq,scramble,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt (show k < 32 by omega)]
    · intro j hj hjk
      simp [path,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (Finset.mem_range.mp hj),Ne.symm hjk,coef]
  have a := expansion_step (s := s) hz (h := 8) (by decide) t init
  have b := expansion_step (s := s) hz (h := 4) (by decide) t a
  have c := expansion_step (s := s) hz (h := 2) (by decide) t b
  refine (expansion_step (s := s) hz (h := 1) (by decide) t c i hi).trans ?_
  simp only [expansion,evaluate,path,coef,Nat.mod_one,ite_true,Option.elim,modpow hz,pow_mul]

end Fourier
end ExpLUT.InitPTX.Ring
