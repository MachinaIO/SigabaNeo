import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveFinish

/-! # A tie is resolved identically for every PTX carry choice -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


open Choice (FiniteLane Path)
variable {c : Test} {r v w : ℕ}

abbrev scratch (a : Site) (t : Threads n m) := Depot.whole a.frame t

theorem resolve (u : Ready a P t) (h : c.Valid) (M : Mem)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64) :
    ∃ N, ∀ s, Live s (c.entry a r v w) →
      FiniteLane P t (scratch a t) M N s (Compared a (c.accept r v w) s) (scratch a t) := by
  classical
  obtain ⟨V,go⟩ := prologue u h M hr hv hw
  let L := fun l => if inputs a t l then V l else M l
  let D := Depot.image a.frame 12 6 (fun _ _ => c.draw r v w) L
  let F := Depot.image a.frame 38 6 (fun _ _ => c.threshold) D
  let N := fun l => if pair a t l then F l else L l
  have out : has a t 38 6 c.threshold N :=
    (Depot.holds a.frame t 38 6 (fun _ _ => c.threshold) D).same
      (fun _ x => ite_eq_left (Or.inl x : pair a t _))
  have dst : has a t 12 6 (c.draw r v w) N :=
    ((Depot.holds a.frame t 12 6 (fun _ _ => c.draw r v w) L).far
      (b:=38) (k':=6) (by decide) (fun _ _ => c.threshold)).same
      (fun _ x => ite_eq_left (Or.inr x : pair a t _))
  refine ⟨N,?_⟩
  intro s live
  obtain ⟨b,p,hb,kb⟩ := go _ live
  have first : Lane P t (scratch a t) M L s b (inputs a t) :=
    (p.toSpec rfl rfl (fun _ _ => rfl) (fun _ x => ite_eq_left x)).inputs
      (fun _ x => (localArea _).mp (.inl x))
  have call : Path P t (scratch a t) L L (a.call.Output b c.ratio c.bucket) b blank :=
    Cutoff.Call.run a.call_code u.code h.bucket (callArgs hb)
  have rest : FiniteLane P t (scratch a t) L N b (Compared a (c.accept r v w) s) (pair a t) := by
    refine call.continueFinite ?_
    intro y hy
    obtain ⟨z,path,hz⟩ := finishCompare (M:=L) u h hr hv hw out dst (fromCall hb hy)
    refine .plain (path.read (fun _ x => (localArea _).mp (.inr x))) ⟨hz.safe,hz.pc,hz.result,?_⟩
    intro i hi ne x hx
    apply hz.frame _ hi ne
    rw [hy.2.2.1 i (hi.trans (by cases a <;> decide)) ne]
    exact kb _ hi _ hx
  exact (FiniteLane.seq first rest (fun _ _ e => (ite_eq_right e).symm)
    (fun _ _ e => (ite_eq_right e).symm)).cast localArea

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
