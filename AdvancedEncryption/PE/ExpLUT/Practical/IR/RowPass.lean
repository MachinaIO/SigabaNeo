import PE.ExpLUT.Practical.IR.RowEdge

/-! Public data can be cached once and used by an arbitrary subsequent ciphertext sweep. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Eval
open ExpLUTIR.Micro

abbrev Layout := (e : ℕ) → Edge e

def save (K : PK p) (A : Mat p) (spec : Layout) : Sweep p.W (Cache p) :=
  fun i m =>
    let x := spec i.val
    offline K x (parent x A (fun j => (m j).output))

def replay (K : PK p) (C : CT p) (A : Under p) (spec : Layout)
    (buffers : Fin p.W → Cache p) : Sweep p.W (Under p) :=
  fun i m =>
    let x := spec i.val
    online K C x (buffers i) (parent x A m)

def join (K : PK p) (C : CT p) (A : FinitePE.Pair p) (spec : Layout)
    (i : Fin p.W) : FinitePE.Pair p :=
  let saved := materialize (save K A.1 spec)
  let output := materialize (replay K C A.2 spec saved)
  ((saved i).output,output i)

theorem separated (h : p.AlgOK) (K : PK p) (C : CT p)
    (A : FinitePE.Pair p) (spec : Layout) :
    join K C A spec = fill (actions K C A) spec p.W := by
  rw [← materialize_eq]
  symm
  apply Micro.sound
  intro i
  let u := save K A.1 spec
  let v := replay K C A.2 spec (materialize u)
  let m := earlier (join K C A spec) i
  change (spec i.val).eval (actions K C A) m =
    ((materialize u i).output,materialize v i)
  rw [current v i]
  change _ = ((materialize u i).output,
    online K C (spec i.val) (materialize u i) (parent _ A.2 (earlier (materialize v) i)))
  rw [current u i]
  exact (pair h K C A (spec i.val) m).symm

structure Two (p : Params) : Prop where
  alg : p.AlgOK
  levels : p.r = 2

variable (h : Two p)
include h

theorem base_pos : 0 < p.B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb,_⟩ := h.alg
  omega

theorem quotient (i : Fin p.W) : i.val/p.B < p.B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw,_⟩ := h.alg
  rw [h.levels,pow_two] at hw
  exact Nat.div_lt_of_lt_mul (hw ▸ i.isLt)

def layout (field : ℕ) : Layout := node p.B p.ell field (base_pos h)

theorem rows (K : PK p) (C : CT p) (A : FinitePE.Pair p) (a : ℕ) (e : Fin p.W) :
    join K C A (layout h a) e = route K C (multiply K C a A) e := by
  rw [separated h.alg,layout,table]
  have r : List.range p.r = [0,1] := by rw [h.levels]; rfl
  simp only [route,r,List.foldl_cons,List.foldl_nil,pow_zero,Nat.div_one,Nat.mul_one,
    pow_one,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.mod_eq_of_lt (quotient h e),
    twoRows,lowRow,actions]
  rfl
end Eval

end
end AdvancedEncryption.ExpLUT.Practical.IR
