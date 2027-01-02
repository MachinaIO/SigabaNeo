import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceState

/-! # Reading both CRT limbs into the carry chain -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Planes Rows
variable {s : Shape} {i j dst : ℕ} {R W : Loc → Prop} {heap : List Alloc}
  {f : Source} {u : Cell.Threads s}

theorem limit_le (h : s.Valid) : limit s ≤ 14 := by
  have := h.gap_le.1
  unfold limit skip
  omega

theorem gt {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    taken (bit (Cmp.gt.on 32 false a b)) = decide (b < a) := by
  simp only [taken_bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Int.ofNat_lt]

section
variable {T : Type} {P : Machine T} {t : T} (code : (P.env t).code = advance_kernel.body)
    (a : Args s dst (P.env t) P.init) (par : ∀ l, Word.Param l → R l) (es : List Word.Edit)

include code a par

/-- The two branches share the same projection of a coefficient index.
They use distinct live registers for the input and output planes. -/
theorem project (h : s.Valid) (hi : i < s.cells) (r : ℕ → ℤ) (j : ℕ) (write : Bool) :
    let M := Word.patch P.init es
    Through P t R W M (if write then writeAt s dst i j r else selected s dst i j r)
      M (if write then ready s dst i j r else readAt s dst i j r) := by
  have lt : i < 2^64 := by have := h.cells_range; omega
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have fit : s.n < 2^64 := by omega
  by_cases short : i < 2^32
  · have g := (highWord_test lt).trans (decide_eq_true short)
    have e := Lift.split_narrow h short
    have d : Exact (.div 32 false) 2 [narrow i,narrow s.n] := by
      rw [narrow_eq hn]; exact exact_div 32 _ h.n_pos hn
    rw [extend_eq hn] at e
    cases write <;>
      refine through (path:=.block 3 [.load s.n] (.branch true (.block 7 [] .stop))) code ?_
    · exact path%[Word.load_param a.n par es,2,congrArg some g,2,d,4,rfl,rfl,rfl,
        congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        True.intro]
    · exact path%[Word.load_param a.n par es,2,congrArg some g,2,d,4,rfl,rfl,rfl,
        congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,True.intro]
  · have g := (highWord_test lt).trans (decide_eq_false short)
    have e := Lift.split_wide h lt
    rw [extend_eq hn] at e
    cases write <;>
      refine through (path:=.block 3 [.load s.n] (.branch false (.block 3 [] (.branch true .stop)))) code ?_
    · exact path%[Word.load_param a.n par es,2,congrArg some g,exact_div 64 _ h.n_pos fit,2,rfl,
        rfl,rfl,rfl,congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        True.intro]
    · exact path%[Word.load_param a.n par es,2,congrArg some g,exact_div 64 _ h.n_pos fit,2,rfl,
        rfl,rfl,rfl,congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,True.intro]
end

def memory (s : Shape) (M : Mem) (f : Source) (i j : ℕ) :=
  Word.patch M (edits s (value s f) i (target s j))

theorem read (h : s.Valid) (placed : Placed heap) (src : Input s dst heap)
    (adm : (call s dst heap).Admits advance_kernel) (hi : x u < s.cells) (hj : j < limit s)
    (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (allow : ∀ l, extra s l → R l) (old : before s (prog s dst heap).init f) :
    let P := prog s dst heap
    let i := x u
    let M := memory s P.init f i j
    Through P u R W M (beginAt s dst i j (term f i)) M (carriedAt s dst i j (term f i)) := by
  let P := prog s dst heap
  let i := x u
  let r := term f i
  let es := edits s (value s f) i (target s j)
  let M := Word.patch P.init es
  have par : ∀ l, Word.Param l → R l := fun _ hl => allow _ (.inl hl)
  have guard := gt (show j < 2^32 by have := limit_le h; omega) (by decide : 10 < 2^32)
  by_cases early : j < planes
  · have g := guard.trans (decide_eq_false (by unfold planes at early; omega))
    have a1 : Through P u R W M (beginAt s dst i j r) M (selected s dst i j r) := by
      refine through (C:=advance_kernel.body) (path:=.block 1 [] (.branch false .stop)) rfl ?_
      exact path%[1,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
    have a2 := project (P:=P) (t:=u) (W:=W) rfl a par es h hi r j false
    have atWord := at_lt h hi early
    have lo := untouched h hi early hj old false
    have up := untouched h hi early hj old true
    have l := lo.load (src.lo.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) atWord)
      (fun l hl => allow l (sourceByte h hi early false l hl))
    have b := up.load (src.hi.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) atWord)
      (fun l hl => allow l (sourceByte h hi early true l hl))
    rw [← right_lo (src.lo.lt placed (by decide) atWord),← codeIndex_eq h hi early] at l
    rw [← right_hi (src.hi.lt placed (by decide) atWord),← codeIndex_eq h hi early] at b
    have add : (crtCode (f i j false) (f i j true)+ofInt 64 (carry r j))%2^64 =
        ofInt 64 (acc r j) := by
      rw [crtCode_eq lo.1 up.1]
      exact step_eq r early
    refine (a1.chain a2).chain (through (C:=advance_kernel.body) (path:=.block 33
      [.load s.stride,.load (f i j false),.load (f i j true)] .stop) rfl ?_)
    exact path%[5,Word.load_param a.stride par es,8,l,2,b,15,rfl,rfl,congrArg some add,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := guard.trans (decide_eq_true (by unfold planes at early; omega))
    have eq : acc r j = carry r j := by rw [acc_eq,input,ite_eq_right early,zero_add]
    refine through (C:=advance_kernel.body) (path:=.block 1 [] (.branch true .stop)) rfl ?_
    exact path%[1,congrArg some g,rfl,rfl,congrArg some (congrArg (ofInt 64) eq.symm),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance
