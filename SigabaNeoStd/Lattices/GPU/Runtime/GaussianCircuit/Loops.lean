import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Clock
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianAccept

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i n a : ℕ} {c : Cursor}
  {t : TapeWord C v.words}

theorem fits_length (h : Valid v) (i : ℕ) (ok : c.Valid v.words) :
    FitsDraw v (v.lengthDraw i c) := by
  have z := length_ok h i ok
  exact ⟨z.1,z.2.trans (by decide)⟩

theorem fits_units (h : Valid v) (i : ℕ) (ok : c.Valid v.words) (n : ℕ) :
    FitsDraw v (v.units i c n) := by
  refine ⟨units_ok h i ok n,?_⟩
  induction n generalizing c with
  | zero => exact (show 1 < D by decide)
  | succ n ih =>
    rw [Input.units]
    split
    · rename_i z
      rw [z];decide
    · exact ih (unit_ok h i ok).1.valid

theorem fits_exp (h : Valid v) (i a : ℕ) (ok : c.Valid v.words) :
    FitsDraw v (v.exponential i a c) :=
  ⟨expFrom_ok h i ok (by decide : 0 < 1) (by have := h.budget ok;omega) _ _,
    (expBit ..).trans (by decide)⟩

def bounded (v : Input) (n : ℕ) (t : TapeWord C v.words) (p : Position C) :=
  if n = 1 then Fetch.pack ⟨lit 0,p,.lit true⟩
  else run v.words v.denom .bounded 1 1 t (.ask (lit n) (lit 0) p)

theorem bounded_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) (pos : 0 < n) (hn : n < B) :
    (bounded v n t p).bits r = drawBits (v.below i n (p.view r)) := by
  rw [bounded]
  split
  · rw [Input.below,ite_eq_left ‹_›,Fetch.pack_eq,Fetch.view,read_lit,Flag.test_lit]
  · have hi := belowLimit i ok pos hn
    have d : FitsDraw v (v.below i n (p.view r)) := ⟨hi.1,hi.2.2.trans (by omega)⟩
    apply run_eq h tape d (below_path (m:=.bounded) h ok pos hn (show 0 < D by decide)) ok
    · simp [Compatible,ask]
    · simp only [ask_view,read_lit]

def sampleLength (v : Input) (t : TapeWord C v.words) (p : Position C) :=
  if v.box then Fetch.pack ⟨lit 1,p,.lit true⟩
  else run v.words v.denom .count 3 1 t (.ask (lit 2) (lit 0) p)

theorem sampleLength_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) :
    (sampleLength v t p).bits r = drawBits (v.lengthDraw i (p.view r)) := by
  have d := fits_length h i ok
  rw [sampleLength,Input.lengthDraw]
  split
  · rw [Fetch.pack_eq,Fetch.view,read_lit,Flag.test_lit]
  · rw [Input.lengthDraw,ite_eq_right ‹_›] at d
    apply run_eq h tape d (geometric_path h i ok (k:=0) (by have := h.budget ok;omega)
      (Nat.lt_succ_self _)) ok
    · simp [Compatible,ask]
    · simp only [ask_view,read_lit]

def sampleUnits (v : Input) (t : TapeWord C v.words) (p : Position C) (n : NatWire C) :=
  Word.choose (n.eq (lit 0)) (Fetch.pack ⟨lit 1,p,.lit true⟩)
    (run v.words v.denom .tests 3 1 t (.ask (lit 2) n p))

theorem sampleUnits_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) (n : NatWire C) (hn : n.read r < D) :
    (sampleUnits v t p n).bits r = drawBits (v.units i (p.view r) (n.read r)) := by
  simp only [sampleUnits,Word.bits_choose,NatWire.test_eq,read_lit,decide_eq_true_eq]
  cases e : n.read r with
  | zero =>
    rw [ite_eq_left rfl,Input.units,Fetch.pack_eq,Fetch.view,read_lit,Flag.test_lit]
  | succ k =>
    rw [ite_eq_right (by omega)]
    rw [e] at hn
    apply run_eq h tape (fits_units h i ok _) (units_path h i ok hn) ok
    · simp [Compatible,ask]
    · rw [ask_view,read_lit,e]

def sampleExp (v : Input) (t : TapeWord C v.words) (p : Position C) (a : NatWire C) :=
  run v.words v.denom .fraction 4 3 t (.ask (lit 1) a p)

theorem sampleExp_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) (a : NatWire C) (ha : a.read r < v.denom) :
    (sampleExp v t p a).bits r = drawBits (v.exponential i (a.read r) (p.view r)) := by
  apply run_eq h tape (fits_exp h i _ ok) (exp_path h ok (by decide : 0 < 1)
    (by have := h.budget ok;omega) ha (by omega : v.budget (p.view r) < v.budget (p.view r)+2)) ok
  · exact fun _ ↦ rfl
  · rw [ask_view,read_lit]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
