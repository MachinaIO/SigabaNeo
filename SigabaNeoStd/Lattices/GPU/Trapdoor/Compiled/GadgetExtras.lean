import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDescent
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateExtra

/-!
# Execution of the redundant digits before the lift

Only the suffix beyond the minimal prefix is written. A successful
iteration preserves the rows before its own and moves to the next
scale in the field. No invariant on partially written rows is needed
on the failure path.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open Entry (Params Id coeff)
open Octet (Complete)
open Sampling (Draw)
open RadixTrace (words)
open Read (stop)
open LoopState (early descending)

variable {p : Params} {k c i l r : ℕ} {j : Job p k} {x y : ℤ} {M N : Mem}
    {f : Tape} {a : Values} {v : ZMod 2013265921} {d : LoopState} {q : Trial.Params}

theorem extra_range {b : ℕ} (le : |y| ≤ 8 * 2^gLog b) : |y| ≤ (limit b : ℤ) := by
  have eq : (limit b : ℤ) = 64 * 2^gLog b := by simp [limit]
  rw [eq]
  have := pow_nonneg (by decide : (0:ℤ) ≤ 2) (gLog b)
  omega

/-- The extra digits start at row K+i. -/
def high (b i : ℕ) := Nat.clog b 2013265921+i

def ExtrasEnd (t : Id p) (s : Thread) (i : ℕ) (v : ZMod 2013265921)
    (o : Option (ZV r × ℕ)) : Prop :=
  match o with
  | none => Abs s 30 (Context.complete t 0 1)
  | some (z,l) =>
    Abs s 166 (Context.loop t (early p (i+r)
      (v - (scaleAt p.base i : ZMod 2013265921) * (Digits.total p.base z : ZMod 2013265921))) l)

def ExtrasSaved (j : Job p k) (M : Mem) (i : ℕ) (o : Option (ZV r × ℕ)) :=
  ∀ z l, o = some (z,l) → ∀ u : Fin r, j.Saved M (high p.base i+u.val) (z u)

def Below (j : Job p k) (M N : Mem) (n : ℕ) :=
  ∀ u, u < n → ∀ y, j.Saved M u y → j.Saved N u y

theorem extras (h : Config p) {o : Option (ZV r × ℕ)}
    (tr : RadixTrace.Extras h.prefixRadix (words p.base p.width f k) (stop p) r c o)
    (setup : Setup p f a) (hc : c ≤ stop p) (mem : Inputs p M)
    (hr : i+r = extraCount p.base p.width)
    (tail : ∀ N, Inputs p N → Below j M N (high p.base i) → ExtrasSaved j N i o →
      Complete j.goal N (fun t s => ExtrasEnd t s i v o)) :
    Complete j.goal M (fun t s => Abs s 166 (Context.loop t (early p i v) c)) := by
  have hw := setup.input.bounded.width.2
  induction tr generalizing M i v with
  | done =>
    refine (tail M mem (fun _ _ _ => id) (fun _ _ _ u => u.elim0)).map ?_
    intro t s ht hs
    simpa [ExtrasEnd,Digits.total] using hs
  | @failed r c draw =>
    have ready := LoopState.extra (v := v) h hw (show i < extraCount p.base p.width by omega)
    refine Draw.execute (j := j) ⟨_,_,ready⟩ hc draw (Trial.extra_binding h.prefixRadix)
      setup.tape mem ?_
    intro N hn keep
    exact missing (j := j) ready (tail N hn (fun _ _ _ u => u.preserves keep)
      (by rintro _ _ e; contradiction))
  | @more r c y l o draw rest ih =>
    have hi : i < extraCount p.base p.width := by omega
    have ready := LoopState.extra (v := v) h hw hi
    have size := count h
    rw [prefix_size h] at size
    have room : high p.base i < p.width := by unfold high; omega
    have hy := extra_range (RadixTrace.extra_bound h.prefixRadix draw)
    refine Draw.execute (j := j) ⟨_,_,ready⟩ hc draw (Trial.extra_binding h.prefixRadix)
      setup.tape mem ?_
    intro K hk keep
    have dest : Guard.target i (extraCount p.base p.width) = 2673 :=
      (ite_eq_right (not_lt.mpr hi.le)).trans (ite_eq_right (ne_of_lt hi))
    refine write (j := j) (l := l) setup true room ready.index hy rfl dest ?_
    intro N ch new old
    have step := ih (i := i+1) (v := Update.reduce p.base i v y)
      (draw.position rfl).2 (hk.change ch) (by omega) (fun L hl below saved => by
        have last : high p.base (i+1) = high p.base i+1 := by unfold high; omega
        have was : Below j M L (high p.base i) := fun a ha z hz =>
          below a (by omega) z (old a (ne_of_lt ha) z (hz.preserves keep))
        have stored : ExtrasSaved j L i
            (o.map fun u => ((Fin.cons y u.1 : ZV (r+1)),u.2)) := by
          intro z c e u
          cases o with
          | none => contradiction
          | some w =>
            cases e
            cases u using Fin.cases with
            | zero =>
              simp only [Fin.val_zero,Nat.add_zero,Fin.cons_zero]
              exact below _ (by omega) _ new
            | succ u =>
              simp only [Fin.cons_succ,Fin.val_succ]
              rw [show high p.base i+(u.val+1) = high p.base (i+1)+u.val by omega]
              exact saved _ _ rfl u
        refine (tail L hl was stored).map ?_
        intro t s ht hs
        cases o with
        | none => exact hs
        | some w =>
          simp only [ExtrasEnd,Option.map_some,RadixTrace.shift_cons,Update.scale_next,
            Update.reduce,show i+(r+1) = i+1+r by omega] at hs ⊢
          exact hs)
    exact step.plain fun _ _ _ hs => Update.extra h setup.input.bounded hi hy hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
