import ExpLUT.InitRingHost

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Fixtures.Host
open Replay LachesisReplayLink Compact16

/-- Product loop in Config::init. -/
def inject (l t : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => inject l t k * fixture.q (l+k) % fixture.q t

theorem inject_ok {t : Nat} (ht : t < 14) (l k : Nat) :
    inject l t k = ((List.range k).map fun d => fixture.q (l+d)).prod % fixture.q t := by
  have hp : 512 < fixture.q t := (modulus ⟨t,ht⟩).1
  induction k with
  | zero => rw [inject,List.range_zero,List.map_nil,List.prod_nil,Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    rw [inject,ih,Nat.mod_mul_mod,List.range_succ,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]

def block (w : Words) (l i : Nat) (bank : Bank) :=
  layer 0 fun t j => w bank (i*Layout.poly l + Layout.index t j) % B

def raw (w : Words) (l : Nat) : Raw where
  anchor i := block w l i .pk
  left i := block w l i .fourth
  trap i k j := signedWord (w .third (Layout.trap l i k j) % B)

/-- Only prelaunch memory is constrained. There is no range check on
the signed trap coefficients. The unused high left towers are free. -/
structure SetupBytes (l m : Nat) (w : Words) : Prop extends Header l w where
  anchor : ∀ i < m+3*l, ∀ t < 2*l, ∀ j < 16,
    w .pk (i*Layout.poly l + Layout.index t j) % B < fixture.q t
  left : ∀ i < m, ∀ t < l, ∀ j < 16,
    w .fourth (i*Layout.poly l + Layout.index t j) % B < fixture.q t
  basisAt : ∀ k < 3*l, ∀ t < l, ∀ j < 16,
    w .cfg (Layout.gadget l k + Layout.index t j) % B =
      if k/3 = t ∧ j = 0 then 2^(10*(k%3)) else 0
  pAt : ∀ t < 2*l, ∀ j < 16,
    w .cfg (Layout.p l + Layout.index t j) % B = if t < l ∧ j = 0 then inject l t l else 0

variable {b : Bool} {w : Words}

theorem data (h : SetupBytes (setupMode b).L (setupMode b).rows w) :
    Inputs (setupMode b).L (setupMode b).rows w fixture (raw w (setupMode b).L) := by
  have lim : 2*(setupMode b).L ≤ 14 := by cases b <;> decide
  refine ⟨header h.toHeader,?_,?_,?_,?_,?_⟩
  · intro i hi t ht j hj
    simp only [raw,block,layer,memo_eq]
    exact ⟨trivial,h.anchor i hi t ht j hj⟩
  · intro i hi t ht j hj
    simp only [raw,block,layer,memo_eq]
    exact ⟨trivial,h.left i hi t ht j hj⟩
  · intros; rfl
  · intro k hk t ht j hj
    simp only [gadget,memo_eq]
    refine ⟨h.basisAt k hk t ht j hj,?_⟩
    have sz : ∀ x : Fin 14, 2^20 < fixture.q x := by decide +kernel
    have hx : 2^20 < fixture.q t := sz ⟨t,by omega⟩
    split
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hx
    omega
  intro t ht j hj
  simp only [injection,memo_eq,h.pAt t ht j hj,inject_ok (show t < 14 by omega),Tables.aux]
  have hp : 0 < fixture.q t := by have := size ht;omega
  split
  · exact ⟨trivial,Nat.mod_lt _ hp⟩
  exact ⟨trivial,hp⟩

/-- Main Setup result on concrete packed inputs. No raw vector, algebraic
side condition or CRT witness is provided by the caller. -/
theorem setup_bytes {p : Dense.Plan} {m : Bytes} {steps : Nat}
    (code : codeReady (setupMode b) (p.kernel .setup))
    (check : setupCheck b (p.kernel .setup).body.toArray)
    (budget : ceiling (setupMode b) ≤ p.fuel)
    (init : Input (setupMode b) p.toLayout steps m)
    (hw : SetupBytes (setupMode b).L (setupMode b).rows
      (actual (setupMode b) p steps .setup m).input) :
    let s := (setupMode b).shape steps
    let g := actual (setupMode b) p steps .setup m
    let r := raw g.input g.a.L
    ∃ u, SegmentRun p s (Dense.stageJobs s .setup) m u ∧
      FiniteSetup g u fixture (reconstruct fixture g.a.L r) r ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) :=
  finite_entry code check budget init (data hw)

end Fixtures.Host
end ExpLUT.InitPTX.Ring
