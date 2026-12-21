import PE.ExpLUT.Practical.Reliability.CalendarRefresh
import PE.ExpLUT.Practical.Reliability.CalendarTwo

/-! Read native words from a compacted lane. Both GPV probes can have different trial numbers and the second table may depend on the first result. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call IntegerTable
set_option maxRecDepth 2700

def readyWord (h : Heap) (j : ℕ) : Option UInt64 :=
  match h j with
  | .raw _ => none
  | .ready x => some x

def readThree (h : Heap) (j : ℕ) (A : Parameters) := do
  let u ← readyWord h j
  let v ← readyWord h (j+1)
  let c ← readyWord h (j+2)
  return Lookup.attempt A u v c

namespace Region
variable {h : Heap} {lane idx : ℕ} {l : List Packet} {base jobs : ℕ}

theorem payload_unit {t : ℕ}
    (rep : (unit base jobs).represents l h lane idx (fun _ => (0,t))) :
    readyWord h lane = some (Uniform.atWord l (base+idx*128) t) := by
  have e := rep (0 : Fin 1) (0 : Fin 1)
  suffices h' : h lane = Cell.ready ((unit base jobs).value l idx 0 t 0) by
    rw [readyWord,h',one_value]
  simp only [pos,offset,shifted,unit,words,Fin.val_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero] at e
  exact e

theorem payload_three {a : Region} (hw : a.width = 3) (c : a.CursorAt)
    (rep : a.represents l h lane idx c) (u : Fin a.draws) (A : Parameters) :
    readThree h (lane*a.words+u.val*3) A =
      some ((a.shifted (c u).1).run l A idx u (c u).2) := by
  have e {j : ℕ} (hj : j < 3) :
      readyWord h (lane*a.words+u.val*3+j) =
        some ((a.shifted (c u).1).value l idx u (c u).2 j) := by
    let k : Fin a.width := ⟨j,by omega⟩
    have he := rep u k
    rw [part] at he
    dsimp only [k] at he
    rw [hw] at he
    change h (lane*a.words+u.val*3+j) = _ at he
    rw [readyWord,he]
  have e0 := e (j:=0) (by decide)
  rw [Nat.add_zero] at e0
  simp only [readThree,e0,e (j:=1) (by decide),e (j:=2) (by decide),bind,
    Option.bind_some,pure,run]

theorem payload_scalar {t : ℕ} (A : Parameters)
    (rep : (triple base jobs).represents l h lane idx (fun _ => (0,t))) :
    readThree h (lane*3) A = some (Lookup.probe A l (base+idx*384+3*t)) := by
  have he := payload_three (a:=triple base jobs) rfl _ rep (0 : Fin 1) A
  have hz : (triple base jobs).shifted 0 = triple base jobs := by simp [shifted]
  rw [← three_value base jobs idx t l]
  simp only [hz,Fin.val_zero,Nat.zero_mul,Nat.add_zero] at he
  exact he

theorem payload_candidate {r j count : ℕ} (hj : j+count ≤ 699196)
    (i : Fin (count*32768)) (t : Fin 640)
    (rep : (triple (j*noise) (count*32768)).represents l h lane i
      (fun _ => (candidateStart (t.val/128) r,t.val%128))) :
    readThree h (lane*3) Cursor.spec = some (Cursor.fetch r l (slotAt hj i) t) := by
  rw [← candidate_probe r l hj i t]
  exact payload_three (a:=triple (j*noise) (count*32768)) rfl _ rep (0 : Fin 1) Cursor.spec

def pairTimes (u v : ℕ) (i : Fin 2) : ℕ × ℕ := (0,if i.val = 0 then u else v)

theorem payload_pair {u v : ℕ} (i : Twin.Lane)
    (rep : (pair base Twin.lanes).represents l h lane (Twin.rank i) (pairTimes u v))
    (A B : Parameters) :
    readThree h (lane*6) A = some (Lookup.probe A l (Twin.base base i+3*u)) ∧
    readThree h (lane*6+3) B = some (Lookup.probe B l (Twin.base base i+384+3*v)) := by
  have hz : (pair base Twin.lanes).shifted 0 = pair base Twin.lanes := by simp [shifted]
  have h₀ := payload_three (a:=pair base Twin.lanes) rfl _ rep (0 : Fin 2) A
  have h₁ := payload_three (a:=pair base Twin.lanes) rfl _ rep (1 : Fin 2) B
  simp only [pairTimes,hz,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,
    ite_false,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at h₀ h₁
  have e₀ := six_value base l A i 0 u
  have e₁ := six_value base l B i 1 v
  simp only [Fin.val_zero,Fin.val_one,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e₀ e₁
  exact ⟨h₀.trans (congrArg some e₀),h₁.trans (congrArg some e₁)⟩

#print axioms payload_unit
#print axioms payload_scalar
#print axioms payload_pair
#print axioms payload_candidate
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
