import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Identity
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Subtract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Key
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Public

/-!
# The public right block on the original key circuit port
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open SigabaNeo.Fixed.Unsigned (blockAt)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {b w : ℕ}

def right (v : BitVec (keyWidth w).n) (j : Fin w) (k : Fin 1024) : ℕ :=
  let payload := v.extractLsb' 0 ((32*1024)*(w*136) + ((32*1024)*w + (32*1024)*136))
  let row := payload.extractLsb' 0 ((32*1024)*w + (32*1024)*136)
  let rhs := row.extractLsb' ((32*1024)*136) ((32*1024)*w)
  (word32 (blockAt (32*1024) rhs j.val) k.val).toNat

theorem right_key (pub : Public w) (key : Secret w) (j : Fin w) (k : Fin 1024) :
    right (keyBits (some (pub,key))) j k = (mainTable.transform (pub (.inr j)) k).val := by
  rw [right,keyBits,BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_right,
    publicBits,BitVec.extractLsb'_append_eq_left]
  have he := tile_at mainTable (.refl (Fin w)) (pub ∘ Sum.inr) j
  rw [Equiv.refl_apply, Function.comp_apply] at he
  rw [he,tile,packed,word32_packed _ _ k.isLt]
  simp only [show Fin.ofNat 1024 k.val = k by
    apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt]]
  have hl := (mainTable.transform (pub (.inr j)) k).val_lt.trans (by decide : 2013265921 < 2^32)
  rw [low32_ofNat hl,toNat_ofNat_lt (hl.trans (by decide))]

def products (a : Left 1024 136 2013265921) (key : Secret w) (f : Values) :=
  ∀ j : Fin w, ∀ k : Fin 1024,
    f (k.val + 1024*j.val) = Table.inner (fun i ↦ secretSlot key mainTable j i k)
      (fun i ↦ mainTable.transform (a i) k) 0

variable {a : Left 1024 136 2013265921} {key : Secret w} {f : Values}

theorem product_value (hw : w ≤ 60) (h : products a key f) (j : Fin w) (k : Fin 1024) :
    values b f (k.val + 1024*j.val) =
      (mainTable.transform
        (publicRow a (rowGadget 1024 2013265921 b) (residues 2013265921 key) (.inr j)) k).val := by
  have hpub := congrFun (congrFun (publicSlots_eq b hw a key) (.inr j)) k
  rw [Function.comp_apply] at hpub
  rw [← hpub,values, gadget, h j k,show (k.val+1024*j.val)/1024 = j.val by omega]
  rfl

variable {pub : Public w}

theorem row_generated (h : Generated b pub key) :
    pub = publicRow (pub ∘ Sum.inl) (rowGadget 1024 2013265921 b) (residues 2013265921 key) := by
  obtain ⟨r,hr⟩ := h.generated
  unfold keyGen trapGenWords at hr
  cases ha : SigabaNeo.Lattices.Trapdoor.MP12.draw (leftEquiv 1024 136 2013265921) r.1 <;> simp [ha] at hr
  cases hx : SigabaNeo.Lattices.Trapdoor.MP12.draw (codeEquiv 1024 136 w 5) r.2 <;> simp [hx,trapGen] at hr
  obtain ⟨rfl,rfl⟩ := hr
  rfl

theorem trapdoor (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    {art : Artifact} (decoded : decodeEntry art = some (kernel b))
    (x : SigabaNeo.Fixed.Env []) (r : BitVec (trapdoorSample b w).circuit.coins)
    (hp : Layout.trapGen b w (tapeBytes (r.cast
      (trapdoorSample_correct b (by omega : w ≤ 60)).coins).toFin) = some (pub,key))
    {dst : Buffer} {heap : List Alloc}
    (h : Input b w dst heap f) (hm : products (pub ∘ Sum.inl) key f) :
    ∃ d, decodeEntry art = some d ∧ ∃ s,
      Result ((launch w dst heap).prog d) s ∧ ∀ j : Fin w, ∀ k : Fin 1024,
        dst.initialized s.mem 4 (k.val + 1024*j.val)
          (right ((((trapdoorSample b w).circuit.run x r).get .here).data) j k) := by
  have hg := (Layout.trapGen_correct hb hc hw hp).1
  obtain ⟨s,ho⟩ := execute h
  refine ⟨_,decoded,s,ho.finished,?_⟩
  intro j k
  rw [← (trapdoorSample_correct b hw).refines x r]
  change dst.initialized s.mem 4 _ (right (keyBits (Layout.trapGen b w
    (tapeBytes (r.cast (trapdoorSample_correct b hw).coins).toFin))) j k)
  have he := product_value (b := b) hw hm j k
  rw [← row_generated hg] at he
  rw [hp,right_key,← he]
  apply ho.read
  · exact (Table.sub _ _).val_lt.trans (by decide)
  obtain ⟨t,ht⟩ := covers (i := k.val + 1024*j.val) (x := 4*w) (by omega)
  refine ⟨t,?_⟩
  change ∀ l, dst.field 4 (k.val+1024*j.val) l → dst.field 4 (index t) l
  rw [ht]
  exact fun _ => id

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
