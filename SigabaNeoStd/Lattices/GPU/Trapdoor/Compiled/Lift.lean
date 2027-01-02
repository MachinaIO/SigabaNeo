import SigabaNeoStd.GPU.PTX.Block.Cuts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Linear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftOffsets

/-! # Lifting a proposal into the scratch CRT fields

The grid writes two residues per component. Only a two-component
proposal uses division to form the interleaved polynomial index. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Recovery Plane


set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1536

def descriptor (s : Shape) (src dst : ℕ) : Launch SampleOp :=
  Launch.linear .lift s.coords [s.packed,src,dst]

abbrev call (s : Shape) (src dst : ℕ) (heap : List Alloc) :=
  (descriptor s src dst).native heap

abbrev prog (s : Shape) (src dst : ℕ) (heap : List Alloc) :
    Machine (Linear.Threads s.coords) := (call s src dst heap).prog lift_kernel

variable {s : Shape} {src dst : ℕ} {heap : List Alloc} {R W : Loc → Prop}

private theorem arguments (h : s.Valid) (hs : src < 2^64) (hd : dst < 2^64)
    (u : Linear.Threads s.coords) :
    let e := (prog s src dst heap).env u
    let m := (prog s src dst heap).init
    Load e Word.Param m (.sp .param) 8 524288 src ∧
    Load e Word.Param m (.sp .param) 8 786432 dst ∧
    Load e Word.Param m (.sp .param) 4 262164 s.dim ∧
    Load e Word.Param m (.sp .param) 4 262148 s.n ∧
    Load e Word.Param m (.sp .param) 4 262168 s.scale ∧
    Load e Word.Param m (.sp .param) 4 262192 s.components ∧
    Load e Word.Param m (.sp .param) 8 262216 s.stride := by
  have addr : ((prog s src dst heap).env u).locate (.sp .param) =
      (lift_kernel.vars 0).locate u.1 u.2 .param := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=lift_kernel.params[1].name) (o:=0) (q:=src)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=lift_kernel.params[2].name) (o:=0) (q:=dst)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=lift_kernel.params[0].name) (o:=20) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h.dim))
  · have hn : s.n < 2^32 := by have := h.n_le; omega
    exact Word.param (name:=lift_kernel.params[0].name) (o:=4) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))

  · have ht : s.scale < 2^32 := by have := h.gap_le; omega
    exact Word.param (name:=lift_kernel.params[0].name) (o:=24) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 6).trans (Nat.mod_eq_of_lt ht))
  · have hc : s.components < 2^32 := by have := s.components_range; omega
    exact Word.param (name:=lift_kernel.params[0].name) (o:=48) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 12).trans (Nat.mod_eq_of_lt hc))
  · exact Word.param (name:=lift_kernel.params[0].name) (o:=72) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      (ShapeFields.stride h)

private def off (u : Linear.Threads s.coords) := Linear.offset (Linear.dims s.coords) u.1 u.2

private theorem guard_eq (h : s.Valid) (u : Linear.Threads s.coords) :
    taken (bit (Cmp.ge.on 64 false (off u) (wide s.dim s.n))) = decide (s.coords ≤ Linear.index u) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.coords < 2^64 := by have := h.coords_range; omega
  rw [off,Linear.offset_eq h.coords_range,wide_eq h.dim hn]
  exact IntOp.ge (Linear.bounded h.coords_range u) hc

private def source (s : Shape) (dst i v : ℕ) : Bindings :=
  [(9,dst),(10,dst),(28,i),(29,262148),(32,extend s.n),(38,v)]

private def beginAt (s : Shape) (dst i v : ℕ) :=
  point (if s.components = 1 then 37 else 54) (source s dst i v)

private def mapped (s : Shape) (dst i v : ℕ) :=
  point 73 [(9,dst),(10,dst),(29,262148),(32,extend s.n),(38,v),
    (69,cell s.n 2 i 0)]

private theorem enter (h : s.Valid) (hd : dst < 2^64) (u : Linear.Threads s.coords)
    (allow : ∀ l, Word.Param l → R l)
    (hi : Linear.index u < s.coords) (addr : src+8*Linear.index u < 2^64)
    {v : ℕ} (load : Load ((prog s src dst heap).env u) R (prog s src dst heap).init
      (.sp .global) 8 (src+8*Linear.index u) v) :
    let P := prog s src dst heap
    Through P u R W P.init (P.env u).start P.init (beginAt s dst (Linear.index u) v) := by
  obtain ⟨src',dst',d,n,_,c,_⟩ := arguments (heap:=heap) (src:=src) h (by omega) hd u
  have indexEq : off u = Linear.index u := Linear.offset_eq h.coords_range u
  have g := (guard_eq h u).trans (decide_eq_false (not_le.mpr hi))
  have address : ptr src (off u) 3 = src+8*Linear.index u := by rw [indexEq]; exact ptr_eq addr
  rw [← address] at load
  have hc : s.components < 2^32 := by have := s.components_range; omega
  have small : taken (bit (Cmp.eq.on 32 true s.components 1)) = decide (s.components = 1) := by
    rw [taken_bit,Bool.eq_iff_iff,signed32 hc (by decide),decide_eq_true_eq]
  by_cases one : s.components = 1
  · have eq := small.trans (decide_eq_true one)
    rw [beginAt,ite_eq_left one]
    refine through (C:=lift_kernel.body)
      (path:=.block 28 [.load src,.load dst,.load s.dim,.load s.n] (.branch false
        (.block 6 [.load v,.load s.components] (.branch true .stop)))) rfl ?_
    exact path%[1,Word.load_param src' allow [],Word.load_param dst' allow [],20,
      Word.load_param d allow [],Word.load_param n allow [],3,congrArg some g,
      3,load,Word.load_param c allow [],1,congrArg some eq,rfl,rfl,
      rfl,rfl,congrArg some indexEq,rfl,rfl,rfl,True.intro]
  · have eq := small.trans (decide_eq_false one)
    rw [beginAt,ite_eq_right one]
    refine through (C:=lift_kernel.body)
      (path:=.block 28 [.load src,.load dst,.load s.dim,.load s.n] (.branch false
        (.block 6 [.load v,.load s.components] (.branch false (.branch true .stop))))) rfl ?_
    exact path%[1,Word.load_param src' allow [],Word.load_param dst' allow [],20,
      Word.load_param d allow [],Word.load_param n allow [],3,congrArg some g,
      3,load,Word.load_param c allow [],1,congrArg some eq,rfl,rfl,rfl,
      rfl,rfl,congrArg some indexEq,rfl,rfl,rfl,True.intro]

private theorem project (h : s.Valid) (two : s.components ≠ 1)
    (u : Linear.Threads s.coords) (hi : Linear.index u < s.coords) (v : ℕ) :
    let i := Linear.index u
    let P := prog s src dst heap
    Through P u R W P.init (beginAt s dst i v) P.init (mapped s dst i v) := by
  intro i P
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have n64 : s.n < 2^64 := by omega
  have hi64 : i < 2^64 := Linear.bounded h.coords_range u
  let cut := point 68 [(9,dst),(10,dst),(29,262148),(32,extend s.n),(38,v),
    (57,i/s.n),(59,i%s.n)]
  have divide : Through P u R W P.init (beginAt s dst i v) P.init cut := by
    rw [beginAt,ite_eq_right two]
    by_cases small : i < 2^32
    · have g := (highWord_test hi64).trans (decide_eq_true small)
      have div := exact_div 32 (narrow i) h.n_pos hn
      have div' : Exact (.div 32 false) 2 [narrow i,narrow (extend s.n)] := by
        rw [extend_eq hn,narrow_eq hn]; exact div
      have eq := split_narrow h small
      refine through (C:=lift_kernel.body)
        (path:=.block 2 [] (.branch true (.block 7 [] .stop))) rfl ?_
      exact path%[2,congrArg some g,2,div',4,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        congrArg some eq.1,congrArg some eq.2,True.intro]
    · have g := (highWord_test hi64).trans (decide_eq_false small)
      have div : Exact (.div 64 false) 2 [i,extend s.n] := by
        rw [extend_eq hn]; exact exact_div 64 i h.n_pos n64
      have eq := split_wide h hi64
      refine through (C:=lift_kernel.body)
        (path:=.block 2 [] (.branch false (.block 3 [] (.branch true .stop)))) rfl ?_
      exact path%[2,congrArg some g,div,2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        congrArg some eq.1,congrArg some eq.2,True.intro]
  apply divide.chain
  refine through (C:=lift_kernel.body) (path:=.block 5 [] .stop) rfl ?_
  exact path%[5,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (projected_eq h hi),True.intro]

private theorem single_value {x : ℕ} (one : s.components = 1) (z : Bool) :
    part s x 0 z = addSign (prime z) x := by
  rw [part,ite_eq_left one,addSign_eq (by cases z <;> decide)]

private theorem low_value {x : ℕ} (h : s.Valid) (two : s.components ≠ 1) (z : Bool) :
    part s x 0 z = reduceCode (prime z) (if z then 3416063705287649453 else 1229782928473866755)
      (lowMask x s.scale) := by
  have hk : s.scale ≤ 64 := h.gap_le.2.trans (by decide)
  have lt := (Nat.mod_lt x (by positivity : 0 < 2^s.scale)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [part,ite_eq_right two,ite_eq_left rfl,lowMask_eq x hk]
  cases z
  · exact (reduce_main lt).symm
  · exact (reduce_aux lt).symm

private theorem high_value {x : ℕ} (h : s.Valid) (two : s.components ≠ 1) (z : Bool) :
    part s x 1 z = addSign (prime z) (signedRight x s.scale) := by
  rw [part,ite_eq_right two,ite_eq_right (by decide : ¬1=0),
    addSign_eq (by cases z <;> decide),signedRight_eq _ (h.gap_le.2.trans (by decide))]

private theorem active (h : s.Valid) (placed : Placed heap)
    (adm : (call s src dst heap).Admits lift_kernel)
    (lower : Region heap 3 s.drawBytes 4 (s.stride*s.n) dst)
    (upper : Region heap 3 (s.drawBytes+4*(s.stride*s.n)) 4 (s.stride*s.n)
      (dst+4*(s.stride*s.n))) (u : Linear.Threads s.coords)
    (allow : ∀ l, Word.Param l → R l) (hi : Linear.index u < s.coords)
    (x : ℕ → ℕ)
    (can : ∀ l, Word.touches (edits s x (Linear.index u)) l → W l)
    (addr : src+8*Linear.index u < 2^64)
    (load : Load ((prog s src dst heap).env u) R (prog s src dst heap).init
      (.sp .global) 8 (src+8*Linear.index u) (x (Linear.index u))) :
    let P := prog s src dst heap
    Retired P u R W P.init (P.env u).start (Word.patch P.init (edits s x (Linear.index u))) := by
  let P := prog s src dst heap
  let i := Linear.index u
  let a := edit s x i 0 false
  let b := edit s x i 0 true
  let c := edit s x i 1 false
  let d := edit s x i 1 true
  let low := a.apply P.init
  let both := b.apply low
  let high := c.apply both
  let all := d.apply high
  have ord : Ordinary lift_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have hd : dst < 2^64 := by
    have := upper.end_le placed
    have hz := lt_stride h hi s.components_range.1
    omega
  obtain ⟨_,_,_,n,scale,_,stride⟩ := arguments (src:=src) (heap:=heap) h (by omega) hd u
  have input := enter (W:=W) h hd u allow hi addr load
  have canWrite (e : ℕ) (he : e < s.components) (z : Bool) (l : Loc)
      (hl : (edit s x i e z).covers l) : W l :=
    can l ⟨_,mem.mpr ⟨e,he,z,rfl⟩,hl⟩
  have first := s.components_range.1
  have bound := lt_stride h hi first
  have hw := lower.lt placed (by decide) bound
  have hu := upper.lt placed (by decide) bound
  have putA : Written W P.init low (Store (P.env u) low (.sp .global) 4
      (dst+4*cell s.n s.components i 0) (part s (x i) 0 false)) :=
    Word.store _ _ (lower.locate adm ord u.1 u.2 (show 0 < 4 by decide) bound) (canWrite 0 first false)
  have putB : Written W low both (Store (P.env u) both .generic 4
      (dst+4*(s.stride*s.n)+4*cell s.n s.components i 0) (part s (x i) 0 true)) :=
    Word.store _ _ (upper.generic placed adm ord rfl u.1 u.2 (show 0 < 4 by decide) bound) (canWrite 0 first true)
  have lptr : ptr dst (cell s.n s.components i 0) 2 = dst+4*cell s.n s.components i 0 :=
    ptr_eq hw
  rw [← lptr] at putA
  rw [← upper_ptr h hu] at putB
  have stride' := Word.load_param stride allow [a]
  have n' := Word.load_param n allow [a]
  by_cases one : s.components = 1
  · have pos : cell s.n s.components i 0 = i := by rw [one,single]
    rw [pos,single_value one] at putA putB
    rw [edits]
    dsimp only
    rw [ite_eq_left one]
    rw [beginAt,ite_eq_left one] at input
    refine input.retire (C:=lift_kernel.body)
      (path:=.block 16 [.store low,.load s.stride,.load s.n,.store both] (.branch true .exit))
      (Live.refl rfl) rfl ?_
    exact path%[6,putA,2,stride',n',4,putB,rfl,rfl,rfl,rfl]
  · have two : s.components = 2 := by have := s.components_range; omega
    have pos : cell s.n s.components i 0 = cell s.n 2 i 0 := by rw [two]
    have secondComp : 1 < s.components := by omega
    have bound' := lt_stride h hi secondComp
    have hw' := lower.lt placed (by decide) bound'
    have hu' := upper.lt placed (by decide) bound'
    have putC : Written W both high (Store (P.env u) high (.sp .global) 4
        (dst+4*cell s.n s.components i 1) (part s (x i) 1 false)) :=
      Word.store _ _ (lower.locate adm ord u.1 u.2 (show 0 < 4 by decide) bound') (canWrite 1 secondComp false)
    have putD : Written W high all (Store (P.env u) all .generic 4
        (dst+4*(s.stride*s.n)+4*cell s.n s.components i 1) (part s (x i) 1 true)) :=
      Word.store _ _ (upper.generic placed adm ord rfl u.1 u.2 (show 0 < 4 by decide) bound')
        (canWrite 1 secondComp true)
    rw [Plane.next] at hw' hu' putC putD
    rw [pos,low_value h one] at putA putB
    rw [← lower_next h hw',pos,high_value h one] at putC
    rw [← upper_next h hu',pos,high_value h one] at putD
    have front := input.chain (project h one u hi _)
    rw [edits]
    dsimp only
    rw [ite_eq_right one]
    refine front.retire (C:=lift_kernel.body)
      (path:=.block 43 [.load s.scale,.store low,.load s.stride,.load s.n,
        .store both,.store high,.store all] .exit) (Live.refl rfl) rfl ?_
    exact path%[Word.load_param scale allow [],13,putA,7,stride',n',4,putB,
      8,putC,4,putD,rfl,rfl,rfl]

def result (s : Shape) (src dst : ℕ) (heap : List Alloc) (x : ℕ → ℕ) :=
  Word.scatter (prog s src dst heap).init s.coords (edits s x)

theorem run (h : s.Valid)
    (input : Region heap 3 0 8 s.coords src)
    (lower : Region heap 3 s.drawBytes 4 (s.stride*s.n) dst)
    (upper : Region heap 3 (s.drawBytes+4*(s.stride*s.n)) 4 (s.stride*s.n)
      (dst+4*(s.stride*s.n)))
    (placed : Placed heap) (adm : (call s src dst heap).Admits lift_kernel)
    (x : ℕ → ℕ) (before : ArrayAt (prog s src dst heap).init 3 0 8 s.coords x) :
    let P := prog s src dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = result s src dst heap x) (initial P) := by
  let extra := fun (_ : Linear.Threads s.coords) (l : Loc) =>
    Word.Param l ∨ bytes 3 0 (8*s.coords) l
  have ord : Ordinary lift_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  refine Word.scatter_grid (idx:=Linear.index) (C:=lift_kernel.body) (extra:=extra)
    (fun _ => rfl) (by decide) ?_ (fun _ hi => Linear.cover h.coords_range hi)
    Linear.unique (fun _ hi _ hj => disjoint h hi hj) ?_ ?_ ?_
  · intro i _ e he
    obtain ⟨d,hd,z,rfl⟩ := mem.mp he
    rfl
  · rintro i _ t l ⟨a,ha,r,hr,rfl⟩ (⟨_,_,eq⟩|⟨j,hj,eq⟩)
    · contradiction
    · obtain ⟨d,_,z,rfl⟩ := mem.mp ha
      have eq' := (Loc.heap.inj eq).2
      have le : 8*s.coords ≤ s.drawBytes := by unfold Shape.drawBytes Shape.drawStatus Shape.v; omega
      simp only [edit,start] at eq'
      split at eq' <;> omega
  · intro t hi
    refine active h placed adm lower upper t (fun l hl => .inl (.inl hl)) hi x
      (fun _ hl => ⟨hi,hl⟩) (input.lt placed (by decide) hi)
      ((before _ hi).load (input.locate adm ord t.1 t.2 (by decide) hi) ?_)
    rintro _ ⟨j,hj,rfl⟩
    exact .inl (.inr ⟨8*Linear.index t+j,by omega,by simp⟩)
  · intro t out
    have hs := input.end_le placed
    have hd := upper.end_le placed
    have hc := h.coords_range
    have hz := lt_stride h hc.1 s.components_range.1
    obtain ⟨a,b,d,n,_⟩ := arguments (src:=src) (dst:=dst) (heap:=heap) h (by omega) (by omega) t
    have g := (guard_eq h t).trans (decide_eq_true out)
    have allow : ∀ l, Word.Param l →
        extra t l ∨ Word.ownsList Linear.index s.coords (edits s x) t l :=
      fun _ hl => .inl (.inl hl)
    refine retire (C:=lift_kernel.body)
      (path:=.block 28 [.load src,.load dst,.load s.dim,.load s.n] (.branch true .exit))
      (Live.refl rfl) rfl ?_
    exact path%[1,Word.load_param a allow [],Word.load_param b allow [],20,
      Word.load_param d allow [],Word.load_param n allow [],3,congrArg some g,rfl,rfl,rfl]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift
