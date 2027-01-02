import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitInitLoop

/-! # PTX execution of the signed-plane initializer -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Rows
variable {s : Shape} {i j src dst : ℕ} {R W : Loc → Prop} {heap : List Alloc}
  {v : ℕ → ℤ} {u : Cell.Threads s}

def extra (s : Shape) (l : Loc) := Word.Param l ∨ bytes 3 s.v (16*s.cells) l

private theorem skip (h : s.Valid) (u : Cell.Threads s)
    (a : Args s src dst ((prog s src dst heap).env u) (prog s src dst heap).init)
    (par : ∀ l, Word.Param l → R l) (out : s.cells ≤ x u) :
    let P := prog s src dst heap
    Retired P u R W P.init (P.env u).start P.init := by
  have g := (Cell.guard_eq h u).trans (decide_eq_true out)
  refine retire (C:=init_digits_kernel.body)
    (path:=.block 15 [.load src,.load dst,.load s.width,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  exact path%[1,Word.load_param a.src par [],Word.load_param a.dst par [],7,
    Word.load_param a.width par [],Word.load_param a.n par [],3,congrArg some g,rfl,rfl,rfl]

private theorem start_run (h : s.Valid) (placed : Placed heap)
    (adm : (call s src dst heap).Admits init_digits_kernel) (hi : x u < s.cells)
    (a : Args s src dst ((prog s src dst heap).env u) (prog s src dst heap).init)
    (allow : ∀ l, extra s l → R l)
    (region : Region heap 3 s.v 16 s.cells (src+s.v))
    (before : image s (prog s src dst heap).init v) :
    let P := prog s src dst heap
    Through P u R W P.init (P.env u).start P.init (atLoop dst (x u) (v (x u)) 0) := by
  have g := (Cell.guard_eq h u).trans (decide_eq_false (not_le.mpr hi))
  have par : ∀ l, Word.Param l → R l := fun l hp => allow l (.inl hp)
  have can : ∀ l, bytes 3 (s.v+16*x u) (8*2) l → R l := by
    rintro _ ⟨b,hb,rfl⟩
    exact allow _ (.inr ⟨16*x u+b,by omega,by rw [Nat.add_assoc]⟩)
  have loc := region.generic placed adm ordinary rfl u.1 u.2 (show 0 < 16 by decide) hi
  have get := (before _ hi).1.vector (before _ hi).2 (by decide) loc can
  have lt := region.lt placed (by decide) hi
  have ptrOk : ptr (src+s.v) (x u) 4 = src+s.v+16*x u := ptr_eq lt
  have pt : ptr (imageBase s src) (Cell.lane u) 4 = src+s.v+16*x u := by
    rw [imageBase_eq h (by omega),Cell.lane_eq h,ptrOk]
  rw [← pt] at get
  refine through (C:=init_digits_kernel.body)
    (path:=.block 15 [.load src,.load dst,.load s.width,.load s.n] (.branch false
      (.block 19 [.load s.dim,.load s.count,.vector [ofInt 64 (v (x u)),ofInt 64 (v (x u)/2^64)]] .stop)))
    rfl ?_
  exact path%[1,Word.load_param a.src par [],Word.load_param a.dst par [],7,
    Word.load_param a.width par [],Word.load_param a.n par [],3,congrArg some g,1,
    Word.load_param a.dim par [],Word.load_param a.count par [],8,rfl,get,7,
    rfl,rfl,rfl,congrArg some (Cell.lane_eq h u),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

def counter (j : ℕ) := (2^32+10-j)%2^32

private theorem tail_run {T : Type} {P : Machine T} {t : T} {M : Mem}
    (code : (P.env t).code = init_digits_kernel.body) (hj : j < planes) (dst i : ℕ) (z : ℤ) :
    Through P t R W M (saved dst i z j) M
      (if j+1 < planes then atLoop dst i z (j+1) else point 103 []) := by
  unfold planes at hj ⊢
  have c : (counter j+4294967295)%2^32 = counter (j+1) := by unfold counter; omega
  have inc : taken (bit (Cmp.ne.on 32 true ((counter j+4294967295)%2^32) 4294967295)) =
      decide (j+1 < 11) := by
    rw [c,taken_bit,Bool.eq_iff_iff]
    change (!Cmp.eq.on 32 true (counter (j+1)) 4294967295) = true ↔ _
    rw [Bool.not_eq_eq_eq_not, Bool.not_true,Bool.eq_false_iff,ne_eq,
      signed32 (show counter (j+1) < 2^32 by unfold counter; omega)
        (by decide : 4294967295 < 2^32),decide_eq_true_eq]
    unfold counter
    omega
  split
  · rename_i next
    have up : (upCount j+24)%2^32 = upCount (j+1) := by unfold upCount; omega
    have down : (downCount j+4294967272)%2^32 = downCount (j+1) := by unfold downCount; omega
    have top : (2^32-11+j+1)%2^32 = 2^32-11+(j+1) := by omega
    have add : (j+1)%2^32 = j+1 := by omega
    refine through (path:=.block 6 [] (.branch true .stop)) code ?_
    exact path%[6,congrArg some (inc.trans (decide_eq_true next)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some up,congrArg some down,congrArg some c,congrArg some top,congrArg some add,True.intro]
  · rename_i last
    refine through (path:=.block 6 [] (.branch false .stop)) code ?_
    exact path%[6,congrArg some (inc.trans (decide_eq_false last)),rfl,rfl,True.intro]

private theorem loop (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (adm : (call s src dst heap).Admits init_digits_kernel) (hi : x u < s.cells)
    (a : Args s src dst ((prog s src dst heap).env u) (prog s src dst heap).init)
    (par : ∀ l, Word.Param l → R l)
    (can : ∀ l, Word.touches (writes s (value s v) (x u)) l → W l) (j : ℕ) (hj : j < planes) :
    let P := prog s src dst heap
    let e := edits s (value s v) (x u)
    Through P u R W (Word.patch P.init (e j)) (atLoop dst (x u) (v (x u)) j)
      (Word.patch P.init (e planes)) (point 103 []) := by
  let P := prog s src dst heap
  let e := edits s (value s v) (x u)
  have head := select_run (P:=P) (t:=u) (W:=W) rfl a par (e j) (v (x u)) (x u) j
  have div := divide (P:=P) (t:=u) (W:=W) rfl a par (e j) h hi (v (x u)) j
  have put := store_run h placed o adm hi hj a par can
  have path := ((head.chain div).chain put).chain (tail_run rfl hj dst (x u) (v (x u)))
  by_cases next : j+1 < planes
  · rw [ite_eq_left next] at path
    exact path.chain (loop h placed o adm hi a par can (j+1) next)
  · rw [ite_eq_right next,show j+1 = planes by omega] at path
    exact path
termination_by planes-j

theorem run (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (adm : (call s src dst heap).Admits init_digits_kernel)
    (region : Region heap 3 s.v 16 s.cells (src+s.v))
    (before : image s (prog s src dst heap).init v) :
    let P := prog s src dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = updated s P.init (value s v)) (initial P) := by
  have lim := region.lt placed (by decide) h.cells_range.1
  have a := arguments (heap:=heap) (src:=src) h (by omega) (o.ptr_lt placed h)
  refine Word.scatter_grid (idx:=Rows.x) (C:=init_digits_kernel.body) (extra:=fun _ => extra s)
    (fun _ => rfl) (by decide) ?_ (fun _ hi => Cell.cover h hi)
    Cell.unique (fun _ hi _ hj => exclusive h hi hj) ?_ ?_ ?_
  · intro i _ e he
    obtain ⟨_,_,_,rfl⟩ := mem.mp he
    rfl
  · intro i hi t l hl he
    obtain ⟨b,hb,rfl⟩ := contains h hi (le_refl _) hl
    unfold extra Shape.drawBytes Shape.drawStatus at he
    rcases he with ⟨_,_,eq⟩|⟨_,_,eq⟩ <;> first | contradiction | cases Loc.heap.inj eq; omega
  · intro u hi
    let W := Word.ownsList Rows.x s.cells (writes s (value s v)) u
    let R := fun l => extra s l ∨ W l
    have head := start_run (R:=R) (W:=W) h placed adm hi (a u) (fun _ he => .inl he) region before
    have body := loop (R:=R) (W:=W) (v:=v) h placed o adm hi (a u)
      (fun _ hl => .inl (.inl hl)) (fun _ hl => ⟨hi,hl⟩) 0 (by decide)
    refine (head.chain body).retire (C:=init_digits_kernel.body) (path:=.exit) (Live.refl rfl) rfl ?_
    exact ⟨rfl,rfl,rfl⟩
  · exact fun u out => skip h u (a u) (fun _ hl => .inl (.inl hl)) out

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
