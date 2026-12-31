import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInput

/-!
# One 128-bit vector write and one signed square per coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Recovery WorkLayout
variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem privateData (base w : ℕ) (draw work : Buffer) :
    Private (n := (4*w)*1*1) (reads base w draw work) (save w draw) where
  free t l a := by
    obtain ⟨b,rfl,_⟩ := duo_heap a
    exact fun e => e.2 _ rfl
  unique t u _ a b := by
    change Id w at t u
    have h : index t = index u := Nat.add_left_cancel (duo_unique a b)
    have pos : 0 < 4*w := by have := WorkLayout.index_lt t; omega
    have ht : row t < 1 := row_bound pos t
    have hu : row u < 1 := row_bound pos u
    exact lane_unique h (by omega)
  inputs c l a b := no_source c l a b.1
  outputs _ _ _ a b := duo_shared b a

theorem separate (apart : draw.slot ≠ work.slot) :
    Separate (n := (4*w)*1*1) (reads base w draw work) (save w draw) (dest (pitch base w) work) where
  inputs := privateData base w draw work
  writes c l a b := source_free c l a b.1
  exclusive := assigned_unique (pitch base w) work
  different _ _ l a b := by
    obtain ⟨i,hi,_⟩ := duo_heap a
    obtain ⟨j,hj,_⟩ := duo_heap b
    exact apart (Loc.heap.inj (hj.symm.trans hi)).1
  heap _ _ _ a := duo_shared a

theorem storeVector {v : ℕ → ℤ} {N : Mem} {kernel : KDecoded}
    (hw : w ≤ 60) (fit : draw.Fits heap (16*(imageIndex w+w*1024)))
    (admit : (launch w draw work heap).Admits kernel)
    (hd : (kernel.vars 0).vars.filter (·.space == .global) = [])
    (aligned : draw.addr%16 = 0) (t : Id w) (hn : backed draw N (halves (imageIndex w) v)) :
    WriteVector (((launch w draw work heap).prog kernel).env t) N (.sp .global)
      8 (off (u draw.addr + wide (u (index t)) 16) (16*imageIndex w)).toNat
      [u (lo (v (index t))),u (hi (v (index t)))] (save w draw t) := by
  have hi := WorkLayout.index_lt t
  have limit := index_limit hw t
  have out := hn.writePair (i := index t) fit admit hd aligned (by omega) t
  rw [addPtr,show 16*(imageIndex w+index t) = 16*index t+(16*imageIndex w) by omega,
    show u (16*index t+(16*imageIndex w)) = u (16*index t) + u (16*imageIndex w) from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride (by omega : index t < 2^32) (by decide : 16 < 2^32)] at out
  rw [off_eq]
  exact out

theorem beginBlock (h : Input base w draw work heap f) (c : Group w) {N : Mem}
    (hn : backed draw N (halves (imageIndex w) f.image)) :
    Begin (n := (4*w)*1*1) (machine base w draw work heap) ports c (keep c) ((f.terms w) c) (reads base w draw work)
      (save w draw) N := by
  intro t ht
  change Id w at t
  let P := machine base w draw work heap
  let x := f.image (index t)
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) t
  have hx : |x| < 2^63 := lt_trans (recover_range (ZMod.val_lt (f.main (index t)))
    (f.aux (index t)).val).2 (by decide)
  have free := (privateData base w draw work).free t
  obtain ⟨s,r,hs⟩ := boot h t N
  obtain ⟨a,b₀,h₀⟩ := sign (P := P) (t := t) (M := P.init) (N := N) (R := reads base w draw work)
    (src := 32) (dst := 33) (a := x) hs hc rfl rfl hx
  obtain ⟨b,b₁,h₁⟩ := Block.block (P := P) (t := t) (M := P.init) (N := N) (R := reads base w draw work)
    h₀ hc hw 1 [] [save w draw t] (loaded draw f t) rfl
    (by simpa only [written,blank,or_false] using free)
    ⟨storeVector h.width h.proposal h.admit rfl h.aligned t hn,rfl,rfl,rfl,rfl,trivial⟩
  simp only [written,blank,or_false] at b₁
  obtain ⟨d,b₂,h₂⟩ := squareHi (P := P) (t := t) (M := P.init) (N := N) (R := reads base w draw work)
    (src := 32) (dst := 34) (a := x) h₁ hc rfl rfl hx
  change t.1 = c at ht
  subst c
  obtain ⟨z,run,hz⟩ := straight (P := P) (t := t) (M := P.init) (N := N) (R := reads base w draw work)
    h₂ hc hw 1 [] (regs ports ports.input t.2.val (x*x) (keep t.1)) rfl
    ⟨congrArg some (product_lo x x),rfl,rfl,rfl,trivial⟩
  refine ⟨z,?_,hz⟩
  exact Block.Spec.inputs (r.before (b₀.before (b₁.after (b₂.before run) free))) (fun _ e => .inl e)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
