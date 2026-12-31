import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillInput

/-!
# The leader reloads the saved sum while all other lanes keep zeros
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

def entryWords (addr : UInt64) (i : ℕ) :=
  list ((frame addr 0 0).take 9) i ++ (List.range 11).map fun k => (22-k,(0:UInt64))

def loaded (addr : UInt64) (i x : ℕ) :=
  list ((frame addr 0 x).take 9 ++ accumulator x) i

theorem Shape.Input.prepare (h : σ.Input base w key draw work k heap f a) (t : Id) :
    let P := σ.machine base w key draw work k heap
    ∃ s, Lane P t stable P.init N (P.env t).start s blank ∧
      Abs s 22 (entryWords (u work.addr) t.2.val) := by
  shapes σ <;>
  · intro P
    have hc := σ.layout base w key draw work k heap
    have flag : (if (u t.2.val).toNat % 2^32 = 0 then (0:UInt64) else 1) =
        if t.2.val = 0 then 0 else 1 := by
      have ht : t.2.val < 256 := t.2.isLt
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    exact straight (P := P) (t := t) (R := stable) (M := P.init) (N := N)
      (σ.initialRegs base w key draw work k heap t) (hc.code t) (hc.window t) 22
      [u work.addr] _ rfl ⟨h.param t (i := 2) (by decide),rfl,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem Shape.Input.reload (h : σ.Input base w key draw work k heap f a) (t : Id) :
    let P := σ.machine base w key draw work k heap
    ∃ s, Lane P t stable P.init N (P.env t).start s blank ∧
      Abs s 34 (loaded (u work.addr) t.2.val f.sum) := by
  shapes σ <;>
  · intro P
    have dev := σ.layout base w key draw work k heap
    obtain ⟨s,p,hs⟩ := h.prepare (N := N) t
    by_cases hz : t.2.val = 0
    · rw [hz] at hs ⊢
      obtain ⟨z,q,hz'⟩ := fall (R := stable) (M := P.init) (N := N) (p := 10) (dest := 34)
        hs (dev.code t) rfl rfl
      obtain ⟨b,r,hb⟩ := straight (R := stable) (M := P.init) (N := N) hz' (dev.code t)
          (dev.window t) 11
        ((List.range 11).map fun i => u (Fixed.word f.sum i)) (loaded (u work.addr) 0 f.sum) rfl
        ⟨h.word t 0 (by decide),
         h.word t 1 (by decide),
         h.word t 2 (by decide),
         h.word t 3 (by decide),
         h.word t 4 (by decide),
         h.word t 5 (by decide),
         h.word t 6 (by decide),
         h.word t 7 (by decide),
         h.word t 8 (by decide),
         h.word t 9 (by decide),
         h.word t 10 (by decide),
         rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      exact ⟨b,p.before (q.before r),hb⟩
    · have gate : look (entryWords (u work.addr) t.2.val) 10 = some 1 := by
        change some (if t.2.val = 0 then (0:UInt64) else 1) = _
        rw [ite_eq_right hz]
      obtain ⟨z,q,hz'⟩ := taken (R := stable) (M := P.init) (N := N) (p := 10) (dest := 34)
        (v := 1) hs (dev.code t) rfl gate (by decide)
      have he : loaded (u work.addr) t.2.val f.sum = entryWords (u work.addr) t.2.val := by
        simp [loaded,entryWords,frame,accumulator,list,hz,Function.comp_def]
      rw [he]
      exact ⟨z,p.before q,hz'⟩

theorem Shape.Input.boot (h : σ.Input base w key draw work k heap f a) (t : Id) :
    let P := σ.machine base w key draw work k heap
    ∃ s, Lane P t stable P.init N (P.env t).start s blank ∧
      Abs s 43 (list (frame (u work.addr) 0 f.sum) t.2.val) := by
  shapes σ <;>
  · intro P
    have dev := σ.layout base w key draw work k heap
    obtain ⟨s,p,hs⟩ := h.reload (N := N) t
    have ht : t.2.val < 256 := t.2.isLt
    have eq : shl64 (low32 (u t.2.val)) 4 = shl64 (u t.2.val) 4 := by
      rw [low32_ofNat (by omega)]
    obtain ⟨z,q,hz⟩ := straight (R := stable) (M := P.init) (N := N) hs (dev.code t) (dev.window t)
        9 []
      (list (frame (u work.addr) 0 f.sum) t.2.val) rfl
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    exact ⟨z,p.before q,hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
