import PE.ExpLUT.Practical.Reliability.CalendarContributions

/-! Offline calendar extension, with signed keys reused across the helper correction, DC and output contractions. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3800

abbrev Grid := Wave → Memory
def modify (Z : Grid) (i : Wave) (f : Memory → Memory) : Grid :=
  fun t => if t = i then f (Z t) else Z t

theorem withdraw {Z : Grid} {x : PolyQ} {t : Wave} (hx : One (Z t) x)
    (i : Wave) (u : PolyQ) (f : Memory → Memory)
    (h : ∀ z a, One z a → One (f z) (a-u)) :
    One (modify Z i f t) (x - if t=i then u else 0) := by
  by_cases he : t=i
  · rw [modify,ite_eq_left he,ite_eq_left he]
    exact h _ _ hx
  · rw [modify,ite_eq_right he,ite_eq_right he,sub_zero];exact hx

theorem deposit {Z : Grid} {x : PolyQ} {t : Wave} (hx : One (Z t) x)
    (i : Wave) (u : PolyQ) (f : Memory → Memory)
    (h : ∀ z a, One z a → One (f z) (a+u)) :
    One (modify Z i f t) (x + if t=i then u else 0) := by
  by_cases he : t=i
  · rw [modify,ite_eq_left he,ite_eq_left he]
    exact h _ _ hx
  · rw [modify,ite_eq_right he,ite_eq_right he,add_zero];exact hx

variable (K : PK calendar) (v : Key calendar)

def helperStep (r : Rank) (Z : Grid) (i : Wave) :=
  let key := keyTile v (posH i r)
  let A := modify Z i (fun z => mac false true i 60 z (pubH K r 0) key)
  modify A (next i r) (correction false key)

def streamed (Z : Grid) (r : Rank) := (List.finRange 256).foldl (helperStep K v r) Z

def finishStep (Z : Grid) (i : Wave) :=
  let key := keyTile v (posD i)
  let A := modify Z i (fun z => mac false true i 30 z (publicDC K) key)
  let small := keyTile v (fun _ : Fin 1 => posI i)
  modify A i (fun z => op false true 0 z small)

def initial : Grid := fun t => if t.val = 0 then single false (K.2.1 0) else clear

def prefetched := keyTile v posO
def offlineOut := evaluated K (n := 0) Fin.elim0

def offlineSum :=
  let h := (List.finRange 45).foldl (streamed K v) (initial K)
  let d := (List.finRange 256).foldl (finishStep K v) h
  fun t : Wave => if t.val = 0 then mac false true 0 60 (d t) (band (offlineOut K) 0) (prefetched v)
           else d t

def targets : Grid := fun t => op true false (256-t.val) clear (offlineSum K v t)

variable (t : Wave)

theorem start_sum : One (initial K t) (messageAt K t) := by
  unfold initial messageAt
  by_cases h : t.val = 0
  · rw [ite_eq_left h,ite_eq_left h];exact single_one _
  · rw [ite_eq_right h,ite_eq_right h];exact clear_eq

variable (hv : restricted v)
include hv

theorem apply_helper (r : Rank) (Z : Grid) (x : PolyQ) (hx : One (Z t) x) (i : Wave) :
    One (helperStep K v r Z i t) (x - helperTerm K v t r i) := by
  have key := keyTile_eq hv (posH i r)
  have h := withdraw hx i
    (contraction i (helperWords (K.2.2.2.1 0) r) (fun j => v (posH i r j)))
    (fun z => mac false true i 60 z (pubH K r 0) (keyTile v (posH i r)))
    (fun _ _ hz => minus_dot i (by decide) hz (pubH_eq K r 0) key)
  rw [helper_term,show ∀ a b c : PolyQ, a-(b-c) = a-b+c from fun a b c => by abel]
  exact deposit h (next i r)
    (∑ j : Lane, negacyclicMul (gad calendar 0 j) (v (posH i r j)))
    (correction false (keyTile v (posH i r))) (fun _ _ hz => correction_left key hz)

theorem apply_stream (Z : Grid) (x : PolyQ) (hx : One (Z t) x) (r : Rank) :
    One (streamed K v Z r t) (x - ∑ i, helperTerm K v t r i) :=
  debit (fun (z : Grid) a => One (z t) a) (helperStep K v r) (helperTerm K v t r)
    (apply_helper K v t hv r) hx

theorem apply_dc (Z : Grid) (x : PolyQ) (hx : One (Z t) x) (i : Wave) :
    One (finishStep K v Z i t) (x - (dcTerm K v t i + idTerm K v t i)) := by
  have h := withdraw hx i (contraction i (primary K) (fun j => v (posD i j)))
    (fun z => mac false true i 30 z (publicDC K) (keyTile v (posD i)))
    (fun _ _ hz => minus_dot i (by decide) hz (offline_dc K) (keyTile_eq hv (posD i)))
  rw [dc_term,id_term,← sub_sub]
  exact withdraw h i (v (posI i))
    (fun z => op false true 0 z (keyTile v (fun _ : Fin 1 => posI i)))
    (fun _ _ hz => minus_eq hz (keyTile_eq hv (fun _ : Fin 1 => posI i) 0))

theorem sum_eq : One (offlineSum K v t) (rowValue K v t) := by
  have h := debit (fun (z : Grid) a => One (z t) a) (streamed K v)
    (fun r => ∑ i, helperTerm K v t r i) (apply_stream K v t hv) (start_sum K t)
  have d := debit (fun (z : Grid) a => One (z t) a) (finishStep K v)
    (fun i => dcTerm K v t i + idTerm K v t i) (apply_dc K v t hv) h
  dsimp only [offlineSum,rowValue]
  rw [tail_term]
  by_cases ht : t.val = 0
  · rw [ite_eq_left ht,ite_eq_left ht]
    exact minus_dot 0 (by decide) d (public_band K (n := 0) Fin.elim0 0 (by decide))
      (keyTile_eq hv posO)
  · rw [ite_eq_right ht,ite_eq_right ht,sub_zero];exact d

theorem targets_eq (T : Trap calendar) :
    One (targets K v t) (target K T date v t).u := by
  rw [target_value]
  exact fresh_rotated _ (sum_eq K v t hv)

#print axioms apply_helper
#print axioms apply_dc
#print axioms targets_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
