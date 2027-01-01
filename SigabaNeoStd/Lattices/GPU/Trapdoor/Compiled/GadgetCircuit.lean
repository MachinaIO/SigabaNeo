import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExecution
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Correction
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

variable {p : Params} {b w : ℕ} {u : Target} {a : Values} {f : Compiled.Tape}

/-- The fields read from the target and the accepted proposal. -/
structure Operands (b : ℕ) (a : Values) (pub : Public w) (u : Target) (x : Generated.Coordinates w) :
    Prop where
  status : a.status = 0
  target : ∀ i : Fin 1024, a.target i.val = (u.coeffs i).val
  ap : ∀ i : Fin 1024, a.ap i.val = ((Transform.ap b pub x).coeffs i).val
  noise : ∀ j : Fin w, ∀ i : Fin 1024, a.noise (Finish.offset (.inr j) i).val =
    ofInt 64 (x (Fintype.equivFin _ (Sum.inr j,i)))

/-- The archived bytes instantiate the symbolic kernel at base two. -/
theorem decoded : decodeEntry gadgetArt = some (kernel 2 31) := by
  rw [binary]
  exact gadget_ptx_decoded

abbrev Reply (p : Params) (x : Generated.Coordinates p.width)
    (ds : Option (Finish.Digits p.width)) (s : State (Id p)) :=
  Correction.Payload p.base p.width p.work p.out s.mem x ds

variable {pub : Public p.width} {t : Secret p.width} {x : Generated.Coordinates p.width}

private theorem lower (o : Operands p.base a pub u x) {z : Finish.Digits p.width} {m : Mem}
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

private theorem residues {m : Mem} {z : Finish.Digits p.width}
    (h : ∀ (j : Fin p.width) (i : Fin 1024),
      Post.Reduced p i.val m j.val (z (Gates.coord j i))) :
    (∀ (j : Fin p.width) (i : Fin 1024),
      p.work.initialized m 4 (2*WorkLayout.pitch p.base p.width+(j.val*1024+i.val))
        (z (Gates.coord j i) % 2013265921).toNat) ∧
    (Recovery.corrections p.base p.width ≠ 1 → ∀ (j : Fin p.width) (i : Fin 1024),
      p.work.initialized m 4 (3*WorkLayout.pitch p.base p.width+(j.val*1024+i.val))
        (z (Gates.coord j i) % 1811939329).toNat) := by
  have count := Post.count p.base p.width
  constructor
  · intro j i
    rw [show 2*WorkLayout.pitch p.base p.width+(j.val*1024+i.val) = Post.index p i.val j.val 0
      by unfold Post.index; omega]
    exact h j i 0 (by omega)
  · intro both j i
    rw [show 3*WorkLayout.pitch p.base p.width+(j.val*1024+i.val) = Post.index p i.val j.val 1
      by unfold Post.index; omega]
    exact h j i 1 (by omega)

theorem answer (gen : Generated p.base pub t) (h : Ready p f a) (o : Operands p.base a pub u x) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Reply p x (Run.onlineDigits gen u x (RadixTrace.online p.base p.width f))) := by
  have can (i : Fin 1024) : a.target i.val < Entry.modulus := by
    rw [o.target]
    exact ZMod.val_lt _
  have eq (i : Fin 1024) : a.diff i.val = (u - Transform.ap p.base pub x).coeffs i := by
    simp [Values.diff,o.target,o.ap,Negacyclic.coeffs_sub]
  let cfg : Config p := widths gen.base gen.cover
  obtain ⟨W,wr,run⟩ := execute cfg h
  refine ⟨W,wr,run.map ?_⟩
  intro s result
  have hs := (Status.status_has _ _).mp result.1
  rw [Run.onlineDigits,← Gates.coeffOrder_sub]
  cases out : Run.digits gen (coeffOrder (fun _ : Unit => u - Transform.ap p.base pub x))
      (RadixTrace.online p.base p.width f) with
  | none =>
    have bad := rejected a f gen _ can o.status eq out
    have limit : a.cap cfg f ≤ 1 := by
      apply Finset.sup_le
      intro i _
      rw [Values.code,Values.invalid,ite_eq_left (can i),o.status]
      split <;> decide
    rw [show a.cap cfg f = 1 by omega] at hs
    let v := fun r => (a.column cfg f (Gates.rowIndex.symm r).val).getD 0
    refine ⟨hs,?_,blocks (digitOrder 1024 (Equiv.punitProd (Fin p.width))) v,?_,?_⟩
    · intro _ e; cases e
    · intro _ e; cases e
    apply residues (p := p)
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
    exact ⟨hs,lower o written,z,fun _ hd => Option.some.inj hd,residues (p := p) (z := z) fun j i => (written i j).1⟩

noncomputable def draw {pub : Public w} {t : Secret w} (gen : Generated b pub t)
    (u : Target) (x : Generated.Coordinates w) (v : ByteArray) :=
  Run.onlineDigits gen u x (RadixTrace.online b w (inputWords v))

/-- The decoded grid and the subcircuit process every byte tape identically. -/
theorem correct (gen : Generated p.base pub t) {v : ByteArray} (h : Ready p (inputWords v) a)
    (o : Operands p.base a pub u x) (hx : ∀ i, |x i| ≤ Lifting.proposal p.base)
    {C : SigabaNeo.Fixed.Unsigned.Context} {r : C.Input}
    {key : Gates.PublicPort C p.width} {y : Gates.Rows C (136+p.width)} {target : Gates.Tile C}
    {feed : Gates.Feed C (Layout.onlineWords p.base p.width)}
    (hk : key.bits r = Gates.publicBits pub) (hy : y.bits r = Gates.rowBits finSumFinEquiv x)
    (hu : target.bits r = Gates.coefficients u)
    (hr : Gates.Reads r feed (Layout.words (Layout.onlineWords p.base p.width) v)) :
    (∃ W : WriteSet,
      (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Reply p x (draw gen u x v))) ∧
    Gates.Represents r (Gates.digitArray p.base p.width (Gates.residual key y target) feed)
      (Gates.rowBits (Equiv.refl (Fin p.width))) (draw gen u x v) := by
  refine ⟨answer gen h o,?_⟩
  rw [draw,Run.onlineDigits,← Gates.coeffOrder_sub,RadixTrace.online,inputWords_window]
  exact Gates.digitArray_eq gen (Gates.residual_eq hk hy hu gen.digits hx) hr

theorem distribution {pub : Public w} {t : Secret w} (gen : Generated b pub t) (u : Target) (x : Generated.Coordinates w) :
    (uniformCoinBytes (8*Layout.onlineWords b w)).map (draw gen u x) =
      digitLaw (widths gen.base gen.cover)
        (coeffOrder (fun _ : Unit => u) - coeffOrder (fun _ : Unit => Transform.ap b pub x)) := by
  rw [← Run.digits_law gen]
  have eq : draw gen u x = Run.onlineDigits gen u x ∘ Layout.online b w ∘
      Layout.words (Layout.onlineWords b w) := by
    funext v
    simp only [draw,RadixTrace.online,inputWords_window,Function.comp_apply]
  rw [eq]
  exact Layout.bytes _ _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
