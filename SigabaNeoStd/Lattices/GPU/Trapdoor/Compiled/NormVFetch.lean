import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVStart
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVProducts

/-! # Reconstructing the optional upper component from its two planes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def raw (s : Shape) (f g : ℕ → ℕ) (c k : ℕ) :=
  let p := cell s (active s c k) 0
  wordPairRaw (f p) (g p)

def upperInput (s : Shape) (src dst c k r : ℕ) :=
  point 60 ((55,r)::(32,0)::(dual s dst c k ++ saved s src c k))

def assembled (s : Shape) (src c k r : ℕ) (v : ℤ) :=
  point 83 ((55,r)::(32,0)::(57,lo v)::(58,hi v)::saved s src c k)

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem fetch (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel) (data : Data s M f g)
    (hi : i < width s) (t : Lanes s) :
    let e := (prog s src dst heap).env t
    Load e (input s) M .generic 4 (IntOp.disp (dst+s.right 0+4*i)) (f i) ∧
    Load e (input s) M .generic 4 (IntOp.disp (dst+s.right 1+4*i)) (g i) := by
  have l := buf.right 0 (by decide)
  have u := buf.right 1 (by decide)
  rw [disp_eq (l.lt placed (by decide) hi),disp_eq (u.lt placed (by decide) hi)]
  constructor
  · refine (data.first i hi).load (l.generic placed adm ordinary rfl t.1 t.2 (by decide) hi) ?_
    rintro _ ⟨b,hb,rfl⟩
    exact .inr (.inl ⟨4*i+b,by omega,by rw [Nat.add_assoc]⟩)
  · refine (data.second i hi).load (u.generic placed adm ordinary rfl t.1 t.2 (by decide) hi) ?_
    rintro _ ⟨b,hb,rfl⟩
    exact .inr (.inr ⟨4*i+b,by omega,by rw [Nat.add_assoc]⟩)

theorem signed {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    AluOp.apply (.shr 64 true) [wordSign (wordPairRaw a b),63] = hi (Recovery.recover a b) := by
  rw [wordPairCode_eq ha hb,sign_limb (recover_bound ha b)]

theorem upperPtr (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (hi : i < s.cells) (ne : s.components ≠ 1) (l : ℕ) (hl : l < 2) :
    IntOp.disp ((dst+s.right l+(((cell s i 0+extend s.n)%2^64) <<< 2)%2^64)%2^64) =
      IntOp.disp (dst+s.right l+4*cell s i 1) := by
  rw [second_eq h hi ne,Nat.shiftLeft_eq,Nat.mul_comm (cell s i 1),Nat.add_mod_mod,
    Nat.mod_eq_of_lt ((buf.right _ hl).lt placed (by decide)
      (cell_lt h hi (by have := s.components_range; omega : 1 < s.components)))]

theorem readUpper (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel) (data : Data s M f g)
    (ne : s.components ≠ 1) (t : Lanes s) (r : ℕ) :
    Through (prog s src dst heap) t (input s) blank M (upperInput s src dst t.1 t.2 r) M
      (assembled s src t.1 t.2 r (coeff s f g (active s t.1 t.2) 1)) := by
  let p := cell s (active s t.1 t.2) 1
  have fit := cell_lt h (active_lt h t) (show 1 < s.components by have := s.components_range; omega)
  have ha : f p < 2^32 := (data.first _ fit).1
  have hb : g p < 2^32 := (data.second _ fit).1
  obtain ⟨l,u⟩ := fetch placed buf adm data fit t
  rw [← upperPtr h placed buf (active_lt h t) ne 0 (by decide)] at l
  rw [← upperPtr h placed buf (active_lt h t) ne 1 (by decide)] at u
  refine through (C:=norm_v_kernel.body)
    (path:=.block 23 [.load (f p),.load (g p)] .stop) rfl ?_
  exact path%[4,l,2,u,15,rfl,rfl,rfl,rfl,congrArg some (wordPairCode_eq ha hb),
    congrArg some (signed ha hb),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem both (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel) (data : Data s M f g) (t : Lanes s) :
    Through (prog s src dst heap) t (input s) blank M (atRead s src dst t.1 t.2) M
      (assembled s src t.1 t.2 (raw s f g t.1 t.2) (highCoeff s f g (active s t.1 t.2))) := by
  let p := cell s (active s t.1 t.2) 0
  have fit := cell_lt h (active_lt h t) s.components_range.1
  obtain ⟨l,u⟩ := fetch placed buf adm data fit t
  have g1 : taken (bit (Cmp.eq.on 32 true s.components 1)) = decide (s.components = 1) := by
    rw [taken_bit,Bool.eq_iff_iff,signed32 (j32 s) (by decide),decide_eq_true_eq]
  unfold highCoeff
  split
  · rename_i yes
    refine through (C:=norm_v_kernel.body)
      (path:=.block 18 [.load (f p),.load (g p)] (.branch true .stop)) rfl ?_
    exact path%[l,2,u,14,congrArg some (g1.trans (decide_eq_true yes)),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
  · rename_i ne
    refine Through.chain ?_ (readUpper h placed buf adm data ne t (raw s f g t.1 t.2))
    refine through (C:=norm_v_kernel.body)
      (path:=.block 18 [.load (f p),.load (g p)] (.branch false .stop)) rfl ?_
    exact path%[l,2,u,14,congrArg some (g1.trans (decide_eq_false ne)),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
