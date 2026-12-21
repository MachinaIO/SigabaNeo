import PE.ExpLUT.Practical.Reliability.CalendarAttempt

/-! Physical triples at a fixed address and a complete 128-attempt scalar with failure. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Lookup
open IntegerTable

/-- Fetch a whole packet even for a unit step. One occurrence is assigned
a fixed triple. Early acceptance does not advance any other occurrence. -/
def fetch (l : List Packet) (j : ℕ) : UInt64 :=
  assemble (List.ofFn (l[j]?.getD (fun _ => 0)))

def probe (A : Parameters) (l : List Packet) (j : ℕ) :=
  attempt A (fetch l j) (fetch l (j+1)) (fetch l (j+2))

theorem exact_triple (A : Parameters) (h : Sized A) (v : Valid A)
    (l : List Packet) (j : ℕ) (hj : j+3 ≤ l.length) :
    probe A l j =
      some ((FiniteSampler.one (table A v)).read (slot (tape l) (j*64) 192)) := by
  have hd : 3 ≤ (l.drop j).length := by rw [List.length_drop]; omega
  rw [slot,(take_drop l j (by omega)).2,show 192 = 3*64 by decide,
    (take_drop _ 3 hd).1, probe]
  have h₀ : j < l.length := by omega
  have h₁ : j+1 < l.length := by omega
  have h₂ : j+2 < l.length := by omega
  rw [List.drop_eq_getElem_cons h₀,List.drop_eq_getElem_cons h₁,List.drop_eq_getElem_cons h₂]
  simp only [fetch,List.getElem?_eq_getElem h₀,List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂,Option.getD_some]
  exact reader A h v _ _ _

theorem block_slice (w : List Bool) (j : ℕ) {n b : ℕ} (i : Fin n) :
    (BitString.block (Extension.slice w j (n*b)) i : BitString b) =
      Extension.slice w (j+b*i.val) b := by
  funext t
  simp only [BitString.block,Extension.slice,finProdFinEquiv,Equiv.coe_fn_mk]
  congr 1
  ring

theorem block_at (A : Parameters) (h : Sized A) (v : Valid A)
    (l : List Packet) (j : ℕ) (hj : j+384 ≤ l.length) (t : Fin 128) :
    probe A l (j + 3*t.val) =
      some ((FiniteSampler.one (table A v)).read (List.ofFn
        (BitString.block (Extension.slice (tape l) (j*64) (128*192)) t : BitString 192))) := by
  have ht := t.isLt
  rw [exact_triple A h v _ _ (by omega),block_slice,
    Extension.slice_list _ _ _ (by rw [tape_size]; omega)]
  rw [show (j+3*t.val)*64 = j*64+192*t.val by ring]

def read (A : Parameters) (l : List Packet) (j : ℕ) (n : ℕ) :=
  Extension.first n fun t => (probe A l (j+3*t.val)).join

theorem read_eq (A : Parameters) (h : Sized A) (v : Valid A)
    (n : ℕ) (l : List Packet) (j : ℕ) (hj : j+3*n ≤ l.length) :
    read A l j n = (FiniteSampler.retries (table A v) n).read (slot (tape l) (j*64) (192*n)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h0 := exact_triple A h v l j (by omega)
    have h1 : (slot (tape l) (j*64) (192*(n+1))).take 192 = slot (tape l) (j*64) 192 := by
      rw [slot,slot,List.take_take]
      simp only [min_eq_left (show 192 ≤ 192*(n+1) by omega)]
    have h2 : (slot (tape l) (j*64) (192*(n+1))).drop 192 =
        slot (tape l) ((j+3)*64) (192*n) := by
      rw [slot,slot,List.drop_take,List.drop_drop]
      rw [show 192*(n+1)-192 = 192*n by omega,show j*64+192 = (j+3)*64 by ring]
    have h3 :
        Extension.first n (fun i => (probe A l (j+3*i.succ.val)).join) =
          read A l (j+3) n := by
      unfold read
      congr 1
      funext i
      rw [Fin.val_succ,show j+3*(i.val+1) = j+3+3*i.val by ring]
    rw [read, Extension.first,FiniteSampler.retries]
    simp only [FiniteSampler.Draw.thenRead,show (FiniteSampler.one (table A v)).size = 192 by rfl,
      h1,h2,h3,show j+3*(0:Fin (n+1)).val = j by simp,h0,Option.join_some,ih (j+3) (by omega)]
    cases (FiniteSampler.one (table A v)).read (slot (tape l) (j*64) 192) <;> rfl

theorem gaussian (A : Parameters) (h : Sized A) (hf : A.factors = factors)
    (l : List Packet) (j : ℕ) (hj : j+384 ≤ l.length) :
    read A l j 128 = FinitePE.gaussian A (tape l) (j*64) := by
  have v := validTable A hf h.lower
  rw [FinitePE.gaussian,dite_eq_left v]
  exact read_eq A h v _ _ _ hj

#print axioms block_at
#print axioms gaussian
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
