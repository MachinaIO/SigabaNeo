import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillContraction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysCutoff

/-!
# Bounds and the saved comparison coin in the refill leader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open WorkLayout

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left right both)
open Arrays (coinWord region)


def span (f : Data) (a : Request) := Trapdoor.contract f.tail a.row

def lower (base X : ℕ) := operand base X - 256

def upper (base X : ℕ) (f : Data) (a : Request) := operand base X + span f a + 256

def coinRegs (σ : Shape) (base w : ℕ) (work : Buffer) (X : ℕ) (f : Data) (a : Request) :=
  Arrays.loaded σ (coins base w work).addr a.word
    (Bounds.bounded σ (operand base X) (span f a) (rest X) (wide base X))

def basics (l : Loc) := both l ∨ region coinWord l

theorem basics_free (l : Loc) (e : basics l) : ¬stable l := by
  rcases e with (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩)|⟨_,_,_,_,rfl⟩ <;> exact id

theorem both_ext (l : Loc) (e : both l) : externalByte l := by
  rcases e with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> trivial

theorem Shape.Input.retained (h : σ.Input base w key draw work k heap f a) :
    Save.Retained base w work (σ.machine base w key draw work k heap).init a := by
  intro i hi
  obtain ⟨b,v⟩ := h.previous.coins i hi
  refine ⟨b,fun j hj => ?_⟩
  simp only [coins]
  rw [show work.offset + 8*coinIndex base w + 8*i + j =
    work.offset + 8*(coinIndex base w+i) + j by omega]
  exact v j hj

theorem Shape.Input.coin (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M)
    (i : ℕ) (hi : i < 3) :
    let P := σ.machine base w key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 8
      (addPtr (coins base w work).addr (8*i)).toNat (a.word i) := by
  have z := Save.getCoin h.ready headLane hi h.retained stable_field
  rw [toNat_ofNat_lt (a.fits i)] at z
  exact z.transport (fun _ => id) hm

theorem coin_writes : (fun l => Bounds.touched l ∨ field 7 l ∨ region coinWord l) =
    basics := by
  funext l
  apply propext
  constructor
  · exact fun e => e.elim (fun v => .inl (Bounds.touched_both v))
      (fun v => v.imp (fun w => .inl ⟨7,by decide,w⟩) id)
  · rintro ((⟨i,hi,e⟩|e)|e)
    · by_cases hi' : i < 7
      · exact .inl (.inr ⟨i,hi',e⟩)
      · obtain rfl : i = 7 := by omega
        exact .inr (.inl e)
    · exact .inl (.inl e)
    · exact .inr (.inr e)

theorem Shape.Input.boundsCoin (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M)
        (init : ∀ l, left l → M l = image (operand base X) 256 M l)
    (hs : Abs s (σ.pc 879) (Bounds.incoming σ (operand base X) (span f a) (rest X)
      (wide base X))) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower base X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z (σ.pc 1014) (coinRegs σ base w work X f a) := by
  shapes σ <;>
  · let V := Arrays.six coinWord a.coin.val
      (Arrays.six Arrays.lowWord 0 (Arrays.six Arrays.highWord 0 N))
    obtain ⟨b,p,hb⟩ := Bounds.run (w := w) (key := key) (draw := draw) (work := work) (k := k)
      (heap := heap) (n := V) (fun _ => wide_fits base X) init (operand_lt base X) hs
    have ptr := (h.param headLane (i := 3) (by decide)).transport (fun _ => id) hm
    have hρ : ∀ b ∈ Bounds.bounded σ (operand base X) (span f a) (rest X) (wide base X),
        b.1 < σ.reg 824 :=
      fun b hb => of_decide_eq_true ((List.all_eq_true.mp
        (show (Bounds.bounded σ (operand base X) (span f a) (rest X) (wide base X)).all
          (fun v => decide (v.1 < σ.reg 824)) = true from rfl)) b hb)
    obtain ⟨z,q,hz⟩ := Arrays.coinStep (L := lower base X) (p := (coins base w work).addr)
      (fun l e => basics_free _ (e.imp (fun u => .inl ⟨7,by decide,u⟩) id))
      hρ hb rfl rfl rfl ptr (h.coin hm)
      (Arrays.image_last (lower base X) 256 a.coin.val 0 0 N)
      (Arrays.image_coin (lower base X) 256 a.coin.val 0 0 N)
    have path := Lane.follow (Block.Spec.inputs p both_ext) q stable_ext
      (fun l e => basics_free _ (.inl (Bounds.touched_both e)))
    rw [coin_writes] at path
    exact ⟨z,path,hz⟩

/-- The right array and all other scratch bytes may have arbitrary initial values. -/
theorem Shape.Input.beginCoin (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hs : Abs s (σ.pc 531) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower base X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z (σ.pc 1014) (coinRegs σ base w work X f a) := by
  classical
  let A : Mem := fun l => if left l then image (operand base X) 256 M l else M l
  have keep : ∀ l, ¬left l → M l = A l := fun _ e => (ite_eq_right e).symm
  have ha : Intact σ base w key draw work k heap A :=
    fun l e => (hm l e).trans (keep l (fun u => left_free l u e))
  have init : ∀ l, left l → A l = image (operand base X) 256 A l :=
    fun l e => (ite_eq_left e).trans (Bounds.Stack.left_same _ _ _ M A l e)
  obtain ⟨b,p,hb⟩ := h.readSaved hm hs
  have pp : Lane (σ.machine base w key draw work k heap) headLane stable M A s b left :=
    DecisionFirst.recast p (fun l e => (Bounds.Stack.left_same _ _ _ M M l e).trans
      (ite_eq_left e).symm)
  obtain ⟨c,q,hc⟩ := h.contract (N := A) hm hb
  obtain ⟨z,v,hz⟩ := h.boundsCoin (N := N) ha init hc
  have r := Block.Spec.seq (pp.after q left_free) v (fun l _ hl => keep l hl)
    (fun l e he => (he (.inl (.inl e))).elim)
  rw [show (fun l => left l ∨ basics l) = basics by
    funext l; exact propext ⟨fun e => e.elim (fun u => .inl (.inl u)) id,Or.inr⟩] at r
  exact ⟨z,r.inputs (fun l e => e.elim (stable_ext l) id),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
