import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVTests

/-! # Writing one value per warp into the shared reduction array -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {t : CTA n} {M N : Mem}
  {x : ℕ → ℤ}

theorem disp_word {i : ℕ} (h : i < 2^32) : ofInt 32 ((i:ℤ)+0) = i := by
  rw [add_zero,asNat,Nat.mod_eq_of_lt h]

theorem store_one (dev : Device P norm_v_kernel.body) (ht : blockOf c t)
    (snap : Snapshot c x N) {v z : Thread}
    (yes : t.2.val%32 = 0 →
      let i := t.2.val
      let y := inWarp x (i/32) (i%32)
      WriteVector (P.env t) N (.sp .shared) 8 (storeAt i) [u (lo y),u (hi y)] (slot c (i/32)) →
      Sends P t (slot c (i/32)) M N v z)
    (no : t.2.val%32 ≠ 0 → Through P t blank blank M v M z) :
    Sends P t (share c t.2) M N v z := by
  unfold share
  split
  · rename_i e
    apply yes e
    have lt : t.2.val/32 < 8 := by omega
    have eq : inWarp x (t.2.val/32) (t.2.val%32) = Reduction.totals x (t.2.val/32) := by
      rw [e,Reduction.totals,ite_eq_left lt]
      rfl
    rw [eq]
    exact snap.write (dev.localTable ht) lt
  · rename_i ne
    exact (no ne).sends

theorem storeFirst (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    (snap : Snapshot c x N) (a b : ℕ → ℤ) :
    Pass.Tail P c M N 234 243 (Pass.totals sqEnd x (firstIn c a b))
      (Pass.list (firstSync c a b)) (fun t => share c t.2.val) := by
  intro t ht s hs
  have h := t.2.isLt
  have live := wire.mpr hs
  rw [Pass.totals,sqEnd,paired,firstInWire hc h] at live
  let i := t.2.val
  let y := inWarp x (i/32) (i%32)
  let rest : Bindings := [(239,skipStore i),(243,storeAt i),(242,1024),(7,c.val),
    (32,lo (a i)),(81,hi (a i)),(82,lo (b i)),(83,hi (b i)),(2,i)]
  let data := (230,lo y)::(234,hi y)::rest
  have win : (P.env t).window+1024 = 1024 := by rw [dev.window]
  have storeEq : ((P.env t).window+1024+((((i%2^32) >>> 1) &&& 2147483632)%2^32))%2^32 =
      storeAt i := by rw [win,address_eq h]
  have setup : Through P t blank blank M
      (point 234 ((230,lo y)::(234,hi y)::[(10,i),(7,c.val),(32,(lo (a i))),(81,(hi (a i))),(82,(lo (b i))),(83,(hi (b i))),(2,i)]))
      M (point 240 data) := by
    refine through (C:=norm_v_kernel.body) (path:=.block 6 [] .stop) (dev.code t) ?_
    exact path%[6,rfl,rfl,rfl,rfl,congrArg some (skip_eq h),congrArg some storeEq,
      congrArg some win,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  have transfer : Sends P t (share c t.2) M N (point 240 data) (point 242 rest) := by
    apply store_one dev ht snap
    · intro e _ _ write
      have g := (test_skip (i:=i)).trans (decide_eq_false (not_not.mpr e))
      have take : Through P t blank blank M (point 240 data) M (point 241 data) := by
        refine through (C:=norm_v_kernel.body) (path:=.branch false .stop) (dev.code t) ?_
        exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]
      refine take.precede (Sends.vector (vs:=[u (lo y),u (hi y)]) (ptr:=.disp 243 32 0) (xs:=[.reg 230,.reg 234])
        (by rw [dev.code];rfl) (congrArg some (disp_word (by unfold storeAt i; omega : storeAt i < 2^32)))
        ?_ rfl write rfl ?_)
      · simp only [List.map_cons,List.map_nil,word_lo,word_hi]; rfl
      · exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    · intro ne
      refine through (C:=norm_v_kernel.body) (path:=.branch true .stop) (dev.code t) ?_
      exact path%[congrArg some ((test_skip (i:=i)).trans (decide_eq_true ne)),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  have copy : Through P t blank blank M (point 242 rest) M
      (point 243 (unpackRegs (Pass.list (firstSync c a b) i))) := by
    rw [firstSyncWire hc h]
    refine through (C:=norm_v_kernel.body) (path:=.block 1 [] .stop) (dev.code t) ?_
    exact path%[1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro]
  obtain ⟨z,go,hz⟩ := (setup.precede (transfer.thenPure copy)) s live
  exact ⟨z,go,wire.mp hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
