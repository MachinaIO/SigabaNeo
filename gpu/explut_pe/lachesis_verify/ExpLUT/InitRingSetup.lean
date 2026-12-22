import ExpLUT.InitRingColumn

/-! Whole-ring Setup, with no twiddles, butterflies or Shoup factors
in the output expression. Each coefficient can be read using any integer
representative of the input anchor. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Replay LachesisReplayLink
namespace Fourier
variable {l m i t j : Nat} {a : Tables} {r : Raw} {w : Words}

theorem constant_product {q : Nat} (x y : Vec (ZMod q)) (hx : ∀ i < 16, i ≠ 0 → x i = 0)
    (hj : j < 16) : schoolbook x y j = x 0*y j := by
  rw [schoolbook,memo_eq,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide))]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp [sign,hj,Nat.mod_eq_of_lt hj]
    · intro k hk hne
      simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hk),hne]
  intro i hi ne
  simp [hx i (Finset.mem_range.mp hi) ne]

def adjustment (a : Tables) (l m : Nat) (r : Raw) (i t : Nat) : Vec Nat :=
  let u := a.modular.down l (r.anchor i)
  let v := (r.data l a).column a.modular m i t
  if t < l then memo 16 fun j => (v j + a.q t - u t j) % a.q t else memo 0 fun _ => 0

def formula (a : Tables) (l m : Nat) (r : Raw) (i t j : Nat) (z : Int) : ZMod (a.q t) :=
  if t < l then (z : ZMod (a.q t)) + (a.aux l : ZMod (a.q t)) *
    (trapColumn a r m i t j - (nearest (a.aux l) z : ZMod (a.q t)))
  else (z : ZMod (a.q t))

theorem cast_mod {q u : Nat} {z : Int} (e : (u : Int) = z%q) :
    (u : ZMod q) = (z : ZMod q) := by
  rw [← Int.cast_natCast,e,ZMod.intCast_mod]

theorem closed (ok : Valid a l) (h : Inputs l m w a r)
    (ht : t < 2*l) (hj : j < 16) {z : Int} (hr : Represents a l (r.anchor i) j z) :
    (expected l m a r i t j : ZMod (a.q t)) = formula a l m r i t j z := by
  let x := injection l a t
  let y := adjustment a l m r i t
  have hx : Canonical a t x := fun k hk => (h.injAt t ht k hk).2
  have hy : Canonical a t y := by
    intro k hk;unfold y adjustment;dsimp only;split
    · rw [memo_eq];exact Nat.mod_lt _ (h.size t ht).1
    rw [memo_eq];exact (h.size t ht).1
  have mul := (multiply ok ht hx hy j hj).2
  have zero : ∀ k < 16, k ≠ 0 → liftVec (a.q t) x k = 0 := by
    intro k _ hk
    simp [liftVec,x,injection,hk]
  rw [constant_product _ _ zero hj] at mul
  simp only [liftVec,memo_eq] at mul
  simp only [expected,SetupData.setup,memo_eq]
  change (((r.anchor i t j + a.modular.mul t x y j) % a.q t : Nat) : ZMod (a.q t)) = _
  rw [ZMod.natCast_mod,Nat.cast_add,cast_mod (hr t ht),mul]
  unfold formula x injection
  simp only [memo_eq,and_true]
  split
  next low =>
    have down := project ok h.toEncoded hr t low
    let v := a.modular.down l (r.anchor i) t j
    have bound : v < a.q t := down.1
    have cv : (v : ZMod (a.q t)) = (nearest (a.aux l) z : ZMod (a.q t)) := cast_mod down.2
    unfold y adjustment
    simp only [low,ite_true,memo_eq,ZMod.natCast_mod]
    rw [Nat.cast_sub (by change v ≤ _;omega),Nat.cast_add,ZMod.natCast_self,add_zero,cv,
      column_cast ok h low i j hj]
  next high => simp

end Fourier
open Fourier

def WholeSetup (g : Launch) (u : Bytes) (a : Tables) (r : Raw) :=
  ∀ i < g.a.rows+3*g.a.L, ∀ t < 2*g.a.L, ∀ j < 16, ∀ z : Int,
    Represents a g.a.L (r.anchor i) j z →
    let x := (formula a g.a.L g.a.rows r i t j z).val
    x < a.q t ∧ g.At u i (g.p.pk+i*Layout.poly g.a.L+Layout.index t j) x

theorem whole_setup {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes} {a : Tables} {r : Raw}
    (code : codeReady (setupMode b) (p.kernel .setup))
    (circuit : setupCheck b (p.kernel .setup).body.toArray)
    (budget : ceiling (setupMode b) ≤ p.fuel)
    (inputs : Input (setupMode b) p.toLayout steps m)
    (hw : Inputs (setupMode b).L (setupMode b).rows
      (actual (setupMode b) p steps .setup m).input a r)
    (ok : Valid a (setupMode b).L) :
    let s := (setupMode b).shape steps
    let g := actual (setupMode b) p steps .setup m
    ∃ u, SegmentRun p s (Dense.stageJobs s .setup) m u ∧
      SetupResult g u a r ∧ WholeSetup g u a r ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,run,result,frame⟩ := setup code circuit budget inputs hw
  refine ⟨u,run,result,?_,frame⟩
  intro i hi t ht j hj z hz
  have out := result i hi t ht j hj
  have eq := closed ok hw (i := i) ht hj hz
  have addr : (formula a (setupMode b).L (setupMode b).rows r i t j z).val =
      expected (setupMode b).L (setupMode b).rows a r i t j :=
    (congrArg ZMod.val eq.symm).trans (ZMod.val_natCast_of_lt out.1)
  exact (congrArg (fun n => n < a.q t ∧
    (actual (setupMode b) p steps .setup m).At u i
      (p.pk+i*Layout.poly (setupMode b).L+Layout.index t j) n) addr).mpr out

end ExpLUT.InitPTX.Ring
