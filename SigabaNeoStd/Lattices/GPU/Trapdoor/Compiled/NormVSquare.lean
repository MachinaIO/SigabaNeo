import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInput

/-!
# One 128-bit vector write and one signed square per coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 390000

open Recovery
variable {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem privateData (draw work : Buffer) :
    Private (n := 124*1*1) (reads draw work) (save draw) where
  free t l a := by
    obtain ⟨b,rfl,_⟩ := duo_heap a
    exact fun e => e.2 _ rfl
  unique t u _ a b := by
    change Id at t u
    have h : index t = index u := Nat.add_left_cancel (duo_unique a b)
    have ht : row t < 1 := row_bound (by decide) t
    have hu : row u < 1 := row_bound (by decide) u
    exact lane_unique h (by omega)
  inputs c l a b := no_source c l a b.1
  outputs _ _ _ a b := duo_shared b a

theorem separate (apart : draw.slot ≠ work.slot) :
    Separate (n := 124*1*1) (reads draw work) (save draw) (dest work) where
  inputs := privateData draw work
  writes c l a b := source_free c l a b.1
  exclusive := assigned_unique work
  different _ _ l a b := by
    obtain ⟨i,hi,_⟩ := duo_heap a
    obtain ⟨j,hj,_⟩ := duo_heap b
    exact apart (Loc.heap.inj (hj.symm.trans hi)).1
  heap _ _ _ a := duo_shared a

theorem store (h : Input draw work heap f) (t : Id) {N : Mem}
    (hn : backed draw N (halves 85760 f.image)) :
    WriteVector ((machine draw work heap).env t) N (.sp .global)
      8 (u draw.addr + wide (u (index t)) 16 + 1372160).toNat
      [u (lo (f.image (index t))),u (hi (f.image (index t)))] (save draw t) := by
  have hi : index t < 31744 := index_bound (by decide) t
  have out := hn.writePair (i := index t) h.proposal h.admit rfl h.aligned (by omega) t
  rw [addPtr,show 16*(85760+index t) = 16*index t+1372160 by omega,
    show u (16*index t+1372160) = u (16*index t) + u 1372160 from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride (by omega : index t < 2^32) (by decide : 16 < 2^32)] at out
  exact out

theorem beginBlock (h : Input draw work heap f) (c : Group) {N : Mem}
    (hn : backed draw N (halves 85760 f.image)) :
    Begin (n := 124*1*1) (machine draw work heap) ports c (keep c) (f.terms c) (reads draw work)
      (save draw) N := by
  intro t ht
  change Id at t
  let P := machine draw work heap
  let x := f.image (index t)
  have hc : (P.env t).code = norm_v_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) norm_v_kernel t
  have hx : |x| < 2^63 := lt_trans (recover_range (ZMod.val_lt (f.main (index t)))
    (f.aux (index t)).val).2 (by decide)
  have free := (privateData draw work).free t
  obtain ⟨s,r,hs⟩ := boot h t N
  obtain ⟨a,b₀,h₀⟩ := sign (P := P) (t := t) (M := P.init) (N := N) (R := reads draw work)
    (src := 32) (dst := 33) (a := x) hs hc rfl rfl hx
  obtain ⟨b,b₁,h₁⟩ := Block.block (P := P) (t := t) (M := P.init) (N := N) (R := reads draw work)
    h₀ hc hw 1 [] [save draw t] (loaded draw f t) rfl
    (by simpa only [written,blank,or_false] using free)
    ⟨store h t hn,rfl,rfl,rfl,rfl,trivial⟩
  simp only [written,blank,or_false] at b₁
  obtain ⟨d,b₂,h₂⟩ := squareHi (P := P) (t := t) (M := P.init) (N := N) (R := reads draw work)
    (src := 32) (dst := 34) (a := x) h₁ hc rfl rfl hx
  change t.1 = c at ht
  subst c
  obtain ⟨z,run,hz⟩ := straight (P := P) (t := t) (M := P.init) (N := N) (R := reads draw work)
    h₂ hc hw 1 [] (regs ports ports.input t.2.val (x*x) (keep t.1)) rfl
    ⟨congrArg some (product_lo x x),rfl,rfl,rfl,trivial⟩
  refine ⟨z,?_,hz⟩
  exact Block.Spec.inputs (r.before (b₀.before (b₁.after (b₂.before run) free))) (fun _ e => .inl e)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
