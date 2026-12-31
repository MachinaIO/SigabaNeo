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

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left right both)
open Arrays (coinWord region)


def span (f : Data) (a : Request) := Trapdoor.contract f.tail a.row

def lower (X : ℕ) := operand X - 256

def upper (X : ℕ) (f : Data) (a : Request) := operand X + span f a + 256

def coinRegs (work : Buffer) (X : ℕ) (f : Data) (a : Request) :=
  Arrays.loaded (coins work).addr a.word (Bounds.bounded (operand X) (span f a) (rest X))

def basics (l : Loc) := both l ∨ region coinWord l

theorem basics_free (l : Loc) (e : basics l) : ¬stable l := by
  rcases e with (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩)|⟨_,_,_,_,rfl⟩ <;> exact id

theorem both_ext (l : Loc) (e : both l) : externalByte l := by
  rcases e with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> trivial

theorem Input.retained (h : Input key draw work k heap f a) :
    Save.Retained work (machine key draw work k heap).init a := by
  intro i hi
  obtain ⟨b,v⟩ := h.previous.coins i hi
  refine ⟨b,fun j hj => ?_⟩
  simp only [coins]
  rw [show work.offset + 5608768 + 8*i + j =
    work.offset + 8*(DecisionFirst.Save.coinIndex+i) + j by
      unfold DecisionFirst.Save.coinIndex; omega]
  exact v j hj

theorem Input.coin (h : Input key draw work k heap f a) (hm : Intact key draw work k heap M)
    (i : ℕ) (hi : i < 3) :
    let P := machine key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 8
      (addPtr (coins work).addr (8*i)).toNat (a.word i) := by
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

theorem Input.boundsCoin (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (init : ∀ l, left l → M l = image (operand X) 256 M l)
    (hs : Abs s 879 (Bounds.incoming (operand X) (span f a) (rest X))) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z 1014 (coinRegs work X f a) := by
  let V := Arrays.six coinWord a.coin.val
    (Arrays.six Arrays.lowWord 0 (Arrays.six Arrays.highWord 0 N))
  obtain ⟨b,p,hb⟩ := Bounds.run (key := key) (draw := draw) (work := work) (k := k)
    (heap := heap) (n := V) init (operand_lt X) hs
  have ptr := (h.param headLane (i := 3) (by decide)).transport (fun _ => id) hm
  have hρ : ∀ b ∈ Bounds.bounded (operand X) (span f a) (rest X), b.1 < 824 :=
    fun b hb => of_decide_eq_true ((List.all_eq_true.mp
      (show (Bounds.bounded (operand X) (span f a) (rest X)).all
        (fun v => decide (v.1 < 824)) = true from rfl)) b hb)
  obtain ⟨z,q,hz⟩ := Arrays.coinStep (L := lower X) (p := (coins work).addr)
    (fun l e => basics_free _ (e.imp (fun u => .inl ⟨7,by decide,u⟩) id))
    hρ hb rfl rfl rfl ptr (h.coin hm)
    (Arrays.image_last (lower X) 256 a.coin.val 0 0 N)
    (Arrays.image_coin (lower X) 256 a.coin.val 0 0 N)
  have path := Lane.follow (Block.Spec.inputs p both_ext) q stable_ext
    (fun l e => basics_free _ (.inl (Bounds.touched_both e)))
  rw [coin_writes] at path
  exact ⟨z,path,hz⟩

/-- The right array and all other scratch bytes may have arbitrary initial values. -/
theorem Input.beginCoin (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 531 (arrived work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z 1014 (coinRegs work X f a) := by
  classical
  let A : Mem := fun l => if left l then image (operand X) 256 M l else M l
  have keep : ∀ l, ¬left l → M l = A l := fun _ e => (ite_eq_right e).symm
  have ha : Intact key draw work k heap A :=
    fun l e => (hm l e).trans (keep l (fun u => left_free l u e))
  have init : ∀ l, left l → A l = image (operand X) 256 A l :=
    fun l e => (ite_eq_left e).trans (Bounds.Stack.left_same _ _ _ M A l e)
  obtain ⟨b,p,hb⟩ := h.readSaved hm hs
  have pp : Lane (machine key draw work k heap) headLane stable M A s b left :=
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
