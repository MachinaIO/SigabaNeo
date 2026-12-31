import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitTrees

/-!
# Saving the image and starting the low square reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout PtxSym.Block.Warp
open Refill (liveAt)
open NormV (reads save privateData)

variable {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem}
    {R W : WriteSet} {base w block i : ℕ} {f : Form} {a b : Values} {p : UInt64} {v : ℤ}

theorem writeImage (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s (storeAt f) (merged f a b block i p v)) (free : ∀ l, W l → ¬R l)
    (out : WriteVector (P.env t) N (.sp .global) 8 (off p (16*imageIndex w)).toNat
      [u (lo (a i + v)),u (hi (a i + v))] W) :
    ∃ z, Lane P t R M N s z W ∧ Abs z (storeAt f+1) (Refill.list (firstFrame f a b block) i) := by
  have single : written [W] = W := by funext l; simp [written,blank]
  obtain ⟨z,run,hz⟩ := Block.block (R := R) (M := M) (N := N) hs hc hw
    1 [] [W] (Refill.list (firstFrame f a b block) i) (by cases f <;> rfl)
    (single.symm ▸ free) (by
      cases f
      · exact ⟨out,rfl,rfl,rfl,rfl,rfl,trivial⟩
      all_goals exact ⟨out,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [single] at run
  exact ⟨z,run,hz⟩

theorem squareLow (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s (storeAt f+1) (Refill.list (firstFrame f a b block) i)) (small : |a i| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (firstInput f).pc (liveAt (firstInput f) (a i*a i) (firstFrame f a b block) i) := by
  obtain ⟨y,r,hy⟩ := squareHi (R := R) (M := M) (N := N)
    (src := 34) (dst := 73+extra f) hs hc (by cases f <;> rfl) (by cases f <;> rfl) small
  have pc : (firstInput f).pc = storeAt f+1+1+1 := by cases f <;> rfl
  rw [pc]
  obtain ⟨z,q,hz⟩ := straight (R := R) (M := M) (N := N) hy hc hw 1 []
    (liveAt (firstInput f) (a i*a i) (firstFrame f a b block) i) (by cases f <;> rfl)
    (by
      cases f
      · exact ⟨congrArg some (product_lo _ _),rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      all_goals exact ⟨congrArg some (product_lo _ _),rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,r.before q,hz⟩

variable {draw work : Buffer} {heap : List Alloc} {d : Data}

def frame (d : Data) (base w c : ℕ) :=
  firstFrame (form base) (atBlock d.low w c) (atBlock d.high w c) (c%(4*w))

theorem layout (base w : ℕ) (draw work : Buffer) (heap : List Alloc) :
    Device (n := (4*w)*1*1) (machine base w draw work heap) (kernel base w).body :=
  device (d := kernel base w) (x := 4*w) (y := 1) (args := [draw.addr,work.addr]) (heap := heap) rfl

theorem atIndex (d : NormV.Data) (t : NormV.Id w) :
    atBlock d w t.1 t.2 = d.image (index t) := rfl

theorem fromBlocks (d : Data) (base : ℕ) (t : NormV.Id w) :
    d.image base (index t) =
      atBlock d.low w t.1 t.2 + scaled base (d.high.image (index t)) := by
  rw [atIndex,scaled,Data.image]

theorem lowProduct (d : Data) (w c i : ℕ) :
    d.terms w 0 c i = atBlock d.low w c i * atBlock d.low w c i := by
  simp only [Data.terms,↓reduceIte]

theorem saveAndSquare (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s (storeAt f) (merged f a b block i p v)) (free : ∀ l, W l → ¬R l)
    (out : WriteVector (P.env t) N (.sp .global) 8 (off p (16*imageIndex w)).toNat
      [u (lo (a i + v)),u (hi (a i + v))] W) (small : |a i| < 2^63) :
    ∃ z, Lane P t R M N s z W ∧
      Abs z (firstInput f).pc (liveAt (firstInput f) (a i*a i) (firstFrame f a b block) i) := by
  obtain ⟨y,r,hy⟩ := writeImage (M := M) hc hw hs free out
  obtain ⟨z,q,hz⟩ := squareLow (R := R) (M := M) (N := N) hc hw hy small
  exact ⟨z,r.after q free,hz⟩

theorem storedVector (h : Input base w draw work heap d) (t : NormV.Id w)
    (hn : backed draw N (halves (imageIndex w) (d.image base))) :
    let x := atBlock d.low w t.1 t.2 + scaled base (d.high.image (index t))
    WriteVector ((machine base w draw work heap).env t) N (.sp .global) 8
      (off (pointer draw t) (16*imageIndex w)).toNat [u (lo x),u (hi x)] (save w draw t) := by
  have vec := NormV.storeVector h.width h.proposal h.admit rfl h.aligned t hn
  rw [fromBlocks] at vec
  exact vec

theorem beforeTree (h : Input base w draw work heap d) (t : NormV.Id w)
    (hn : backed draw N (halves (imageIndex w) (d.image base))) :
    let P := machine base w draw work heap
    ∃ z, Lane P t (reads base w draw work) P.init N
      (P.env t).start z (save w draw t) ∧
      Abs z (firstInput (form base)).pc
        (liveAt (firstInput (form base)) (d.terms w 0 t.1 t.2) (frame d base w t.1) t.2) := by
  intro P
  have hc : (P.env t).code = (program (form base) base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) t
  have free := (privateData base w draw work).free t
  obtain ⟨s,p,hs⟩ := assembled h t N
  have lim : |atBlock d.low w t.1 t.2| < 2^63 := by rw [atIndex]; exact bound _ _
  obtain ⟨z,r,hz⟩ := saveAndSquare (P := P) (t := t) (M := P.init)
    (N := N) (R := reads base w draw work) (W := save w draw t) hc hw hs free
    (storedVector h t hn) lim
  refine ⟨z,p.before r,?_⟩
  rw [lowProduct]
  exact hz

theorem firstPending (h : Input base w draw work heap d) (c : NormV.Group w)
    (hn : backed draw N (halves (imageIndex w) (d.image base))) :
    let P := machine base w draw work heap
    Pass.Pending P c (initial P) (reads base w draw work) (save w draw) N firstSum.pc
      (Pass.totals firstSum (d.terms w 0 c) (frame d base w c)) := by
  intro P
  have init : Pass.Ready P c (initial P) (reads base w draw work)
      (fun t z => z = (P.env t).start) :=
    fun w => ⟨_,(Segment.refl P (warpOf c w) (initial P)).inputs (fun _ e => e.elim),
      fun _ _ => ⟨_,Lane.nil _,rfl⟩⟩
  have priv := privateData base w draw work
  refine init.reduce (layout base w draw work heap) ⟨priv.free,priv.unique⟩
    (firstInput_saved _) rfl
    (firstWarps (form base) base w (atBlock d.low w c) (atBlock d.high w c) (c.val%(4*w))) ?_
  intro t ht z hz
  change t.1 = c at ht
  subst z c
  exact beforeTree h t hn

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
