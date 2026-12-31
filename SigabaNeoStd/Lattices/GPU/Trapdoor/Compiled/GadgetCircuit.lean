import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExecution
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Syndrome

/-!
# Agreement of the compiled gadget sampler with the online digit circuit

The launch reads a canonical target, the cached public product and an
accepted perturbation. Its status covers exhaustion in any coefficient.
On success its residues feed the transform and its signed lower rows
already have the layout required by the final kernel.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine)
open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

set_option synthInstance.maxSize 2048

variable {p : Params} {pub : Public 31} {t : Secret 31} {u : Target}
  {x : Generated.Coordinates 31} {a : Values} {f : Compiled.Tape}

/-- The fields read from the target and the accepted proposal. -/
structure Operands (a : Values) (pub : Public 31) (u : Target) (x : Generated.Coordinates 31) :
    Prop where
  status : a.status = 0
  target : ∀ i : Fin 1024, a.target i.val = (u.coeffs i).val
  ap : ∀ i : Fin 1024, a.ap i.val = ((Transform.ap 2 pub x).coeffs i).val
  noise : ∀ j : Fin 31, ∀ i : Fin 1024, a.noise (Finish.offset (.inr j) i).val =
    ofInt 64 (x (Fintype.equivFin _ (Sum.inr j,i)))

/-- Even an exhausted grid initializes every digit residue. The transforms
still run in that case, and the last kernel clears the entire reply. -/
def Reply (p : Params) (x : Generated.Coordinates 31) (ds : Option (Finish.Digits 31))
    (s : State (Id p)) : Prop :=
  (Status.status p).Has s.mem (if ds.isSome then 0 else 1) ∧
  Finish.Lower x ds p.out s.mem ∧
  ∃ z : Finish.Digits 31, (∀ d, ds = some d → z = d) ∧ ∀ j : Fin 31, ∀ i : Fin 1024,
    p.work.initialized s.mem 4 (Post.first+i.val+1024*j.val)
      (z (Gates.coord j i) % 2013265921).toNat

private theorem lower (o : Operands a pub u x) {z : Finish.Digits 31} {m : Mem}
    (h : ∀ i : Fin 1024, Published p a i.val (fun j => z (Gates.coord j i)) m) :
    Finish.Lower x (some z) p.out m := by
  intro d hd j i
  cases hd
  have he : Entry.rows+i.val+1024*j.val = (Finish.offset (.inr j) i).val := by
    rw [Finish.lower_val,Entry.rows]
    omega
  have stored := (h i j).2
  rw [he,o.noise,Nat.add_comm (ofInt 64 _)] at stored
  have sum := Candidate.add_ofInt (x (Fintype.equivFin _ (Sum.inr j,i))) (z (Gates.coord j i))
  change (ofInt 64 _ + ofInt 64 _) % 2^64 = _ at sum
  rw [sum] at stored
  exact stored

theorem answer (gen : Generated 2 pub t) (h : Ready p f a) (o : Operands a pub u x) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Reply p x (Run.onlineDigits gen u x (Column.online f))) := by
  have can (i : Fin 1024) : a.target i.val < Entry.modulus := by
    rw [o.target]
    exact ZMod.val_lt _
  have eq (i : Fin 1024) : a.diff i.val = (u - Transform.ap 2 pub x).coeffs i := by
    simp [Values.diff,o.target,o.ap,Negacyclic.coeffs_sub]
  obtain ⟨W,wr,run⟩ := execute h
  refine ⟨W,wr,run.map ?_⟩
  intro s result
  have hs := result.1
  rw [Run.onlineDigits,← Gates.coeffOrder_sub]
  cases out : Run.digits gen (coeffOrder (fun _ : Unit => u - Transform.ap 2 pub x))
      (Column.online f) with
  | none =>
    have bad := rejected a f gen _ can o.status eq out
    have limit : a.cap f ≤ 1 := by
      apply Finset.sup_le
      intro i _
      rw [Values.code,Values.invalid,ite_eq_left (can i),o.status]
      split <;> decide
    rw [show a.cap f = 1 by omega] at hs
    let v := fun r => (a.column f (Gates.rowIndex.symm r).val).getD 0
    refine ⟨hs,?_,blocks (digitOrder 1024 (Equiv.punitProd (Fin 31))) v,?_,?_⟩
    · intro _ e; cases e
    · intro _ e; cases e
    intro j i
    rw [blocks_apply,index j i]
    simp only [v,Equiv.symm_apply_apply]
    exact (result.2 i.val i.isLt j).1
  | some z =>
    obtain ⟨ok,cols⟩ := accepted a f gen _ can o.status eq out
    have written (i : Fin 1024) : Published p a i.val (fun j => z (Gates.coord j i)) s.mem := by
      have v := result.2 i.val i.isLt
      rw [cols i] at v
      exact v
    rw [ok] at hs
    exact ⟨hs,lower o written,z,fun _ hd => Option.some.inj hd,fun j i => (written i j).1⟩

noncomputable def draw (gen : Generated 2 pub t) (u : Target) (x : Generated.Coordinates 31)
    (v : ByteArray) := Run.onlineDigits gen u x (Column.online (inputWords v))

theorem correct (gen : Generated 2 pub t) {v : ByteArray} (h : Ready p (inputWords v) a)
    (o : Operands a pub u x) (hx : ∀ i, |x i| ≤ Lifting.proposal 2)
    {C : SigabaNeo.Fixed.Unsigned.Context} {r : C.Input}
    {key : Gates.PublicPort C 31} {y : Gates.Rows C (136+31)} {target : Gates.Tile C}
    {feed : Gates.Feed C (Layout.onlineWords 2 31)}
    (hk : key.bits r = Gates.publicBits pub) (hy : y.bits r = Gates.rowBits finSumFinEquiv x)
    (hu : target.bits r = Gates.coefficients u)
    (hr : Gates.Reads r feed (Layout.words (Layout.onlineWords 2 31) v)) :
    (∃ d, decodeEntry gadgetArt = some d ∧ ∃ W : WriteSet,
      (∀ l, W l → writable p l) ∧
      Maximum.Executes ((Entry.launch p).prog d) W (Reply p x (draw gen u x v))) ∧
    Gates.Represents r (Gates.digitArray 2 31 (Gates.residual key y target) feed)
      (Gates.rowBits (Equiv.refl (Fin 31))) (draw gen u x v) := by
  refine ⟨⟨_,gadget_ptx_decoded,answer gen h o⟩,?_⟩
  rw [draw,Run.onlineDigits,← Gates.coeffOrder_sub,Column.online,inputWords_window]
  exact Gates.digitArray_eq gen (Gates.residual_eq hk hy hu gen.digits hx) hr

theorem distribution (gen : Generated 2 pub t) (u : Target) (x : Generated.Coordinates 31) :
    (uniformCoinBytes (8*Read.tapeWords)).map (draw gen u x) =
      digitLaw (widths gen.base gen.cover)
        (coeffOrder (fun _ : Unit => u) - coeffOrder (fun _ : Unit => Transform.ap 2 pub x)) := by
  have size : Read.tapeWords = Layout.onlineWords 2 31 := by
    rw [Layout.onlineWords,Column.length]
    rfl
  rw [← Run.digits_law gen,size]
  have eq : draw gen u x = Run.onlineDigits gen u x ∘ Layout.online 2 31 ∘
      Layout.words (Layout.onlineWords 2 31) := by
    funext v
    simp only [draw,Column.online,inputWords_window,Function.comp_apply]
  rw [eq]
  exact Layout.bytes _ _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
