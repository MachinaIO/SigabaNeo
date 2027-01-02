import SigabaNeoStd.GPU.PTX.Block.Cuts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeFinish
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Linear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShapeFields

/-! # The final correction of a preimage

The status word lies beyond the coefficient array. On success the gadget
tail is preserved, and on failure every coefficient is zeroed. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Recovery


set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1536

def descriptor (s : Shape) (src work dst : ℕ) : Launch SampleOp :=
  Launch.linear .finish s.coords [s.packed,src,work,dst]

abbrev call (s : Shape) (src work dst : ℕ) (heap : List Alloc) :=
  (descriptor s src work dst).native heap

abbrev prog (s : Shape) (src work dst : ℕ) (heap : List Alloc) :
    Machine (Linear.Threads s.coords) := (call s src work dst heap).prog finish_kernel

variable {s : Shape} {src work dst : ℕ} {heap : List Alloc} {R W : Loc → Prop}

private theorem arguments (h : s.Valid) (hs : src < 2^64) (hw : work < 2^64) (hd : dst < 2^64)
    (u : Linear.Threads s.coords) (allow : ∀ l, Word.Param l → R l) :
    let e := (prog s src work dst heap).env u
    let m := (prog s src work dst heap).init
    Load e R m (.sp .param) 8 524288 src ∧
    Load e R m (.sp .param) 8 786432 work ∧
    Load e R m (.sp .param) 8 1048576 dst ∧
    Load e R m (.sp .param) 4 262164 s.dim ∧
    Load e R m (.sp .param) 4 262148 s.n ∧
    Load e R m (.sp .param) 4 262264 s.m ∧
    Load e R m (.sp .param) 4 262196 s.corrections ∧
    Load e R m (.sp .param) 8 262216 s.stride := by
  have addr : ((prog s src work dst heap).env u).locate (.sp .param) =
      (finish_kernel.vars 0).locate u.1 u.2 .param := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=finish_kernel.params[1].name) (o:=0) (q:=src)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=finish_kernel.params[2].name) (o:=0) (q:=work)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hw)
  · exact Word.param (name:=finish_kernel.params[3].name) (o:=0) (q:=dst)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=finish_kernel.params[0].name) (o:=20) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h.dim))
  · have hn : s.n < 2^32 := by have := h.n_le; omega
    exact Word.param (name:=finish_kernel.params[0].name) (o:=4) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))

  · exact Word.param (name:=finish_kernel.params[0].name) (o:=120) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 30).trans (Nat.mod_eq_of_lt h.m_range.2))
  · have hc : s.corrections < 2^32 := by have := s.corrections_range; omega
    exact Word.param (name:=finish_kernel.params[0].name) (o:=52) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 13).trans (Nat.mod_eq_of_lt hc))
  · exact Word.param (name:=finish_kernel.params[0].name) (o:=72) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      (ShapeFields.stride h)

private def off (u : Linear.Threads s.coords) := Linear.offset (Linear.dims s.coords) u.1 u.2

private theorem guard_eq (h : s.Valid) (u : Linear.Threads s.coords) :
    taken (bit (Cmp.ge.on 64 false (off u) (wide s.dim s.n))) = decide (s.coords ≤ Linear.index u) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.coords < 2^64 := by have := h.coords_range; omega
  rw [off,Linear.offset_eq h.coords_range,wide_eq h.dim hn]
  exact IntOp.ge (Linear.bounded h.coords_range u) hc

theorem prefix_le (s : Shape) : s.m*s.n ≤ s.coords :=
  Nat.mul_le_mul_right _ (Nat.le_add_right ..)

private theorem guard_tail (h : s.Valid) (u : Linear.Threads s.coords) :
    taken (bit (Cmp.ge.on 64 false (off u) ((s.m*extend s.n)%2^64))) =
      decide (s.m*s.n ≤ Linear.index u) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.m*s.n < 2^64 := by have := h.coords_range; have := prefix_le s; omega
  rw [off,Linear.offset_eq h.coords_range,extend_eq hn,Nat.mod_eq_of_lt hc]
  exact IntOp.ge (Linear.bounded h.coords_range u) hc

private theorem status_ptr (h : s.Valid) (hd : dst+8*s.coords < 2^64) :
    IntOp.disp (((((extend s.dim*extend s.n)%2^64) <<< 3)%2^64 + dst)%2^64) = dst+8*s.coords := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.dim*s.n < 2^64 := by unfold Shape.coords at hd; omega
  rw [extend_eq hn,extend_eq h.dim,Nat.mod_eq_of_lt hc,Nat.add_comm _ dst]
  exact ptr_eq hd

private theorem extra_ptr (h : s.Valid) {u : Linear.Threads s.coords}
    (hw : work+4*(s.stride*s.n)+4*Linear.index u < 2^64) :
    IntOp.disp (((((((s.stride*extend s.n)%2^64) <<< 2)%2^64 + work)%2^64) +
      ((off u <<< 2)%2^64))%2^64) = work+4*(s.stride*s.n)+4*Linear.index u := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.stride*s.n < 2^64 := by omega
  rw [extend_eq hn,Nat.mod_eq_of_lt hc,Nat.shiftLeft_eq,Nat.mul_comm _ (2^2),show (2:ℕ)^2=4 by decide,
    Nat.mod_eq_of_lt (show 4*(s.stride*s.n) < 2^64 by omega),Nat.add_comm _ work,
    Nat.mod_eq_of_lt (show work+4*(s.stride*s.n) < 2^64 by omega),off,Linear.offset_eq h.coords_range]
  exact ptr_eq hw

private theorem test_eq {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    taken (bit (Cmp.eq.on 32 true a b)) = decide (a = b) := by
  rw [taken_bit,Bool.eq_iff_iff,signed32 ha hb,decide_eq_true_eq]

def value (s : Shape) (st x lo hi : ℕ) :=
  if st = 0 then
    (x+ofInt 64 (if s.corrections = 1 then centered lo else recover lo hi))%2^64
  else 0

def length (s : Shape) (st : ℕ) := if st = 0 then s.m*s.n else s.coords

theorem length_le (s : Shape) (st : ℕ) : length s st ≤ s.coords := by
  unfold length
  split
  · exact prefix_le _
  · exact le_rfl

private theorem paths (h : s.Valid) (hs : src < 2^64) (hw : work < 2^64)
    (hd : dst+8*s.coords < 2^64) (u : Linear.Threads s.coords)
    (allow : ∀ l, Word.Param l → R l)
    {st x lo hi : ℕ} {N : Mem} (hst : st < 2^32)
    (readStatus : Linear.index u < s.coords →
      Load ((prog s src work dst heap).env u) R (prog s src work dst heap).init
        .generic 4 (dst+8*s.coords) st)
    (inputs : st = 0 → Linear.index u < s.m*s.n →
      let i := Linear.index u
      let P := prog s src work dst heap
      src+8*i < 2^64 ∧ work+4*i < 2^64 ∧ lo < 2^32 ∧
      Load (P.env u) R P.init (.sp .global) 8 (src+8*i) x ∧
      Load (P.env u) R P.init (.sp .global) 4 (work+4*i) lo ∧
      (s.corrections ≠ 1 → work+4*(s.stride*s.n)+4*i < 2^64 ∧ hi < 2^32 ∧
        Load (P.env u) R P.init .generic 4 (work+4*(s.stride*s.n)+4*i) hi))
    (store : Linear.index u < length s st →
      Written W (prog s src work dst heap).init N
        (Store ((prog s src work dst heap).env u) N (.sp .global) 8
          (dst+8*Linear.index u) (value s st x lo hi)))
    (skip : ¬Linear.index u < length s st → (prog s src work dst heap).init = N) :
    let P := prog s src work dst heap
    Retired P u R W P.init (P.env u).start N := by
  obtain ⟨src',work',dst',d,n,m,c,b⟩ :=
    arguments (heap:=heap) (dst:=dst) h hs hw (by omega) u allow
  by_cases outside : s.coords ≤ Linear.index u
  · have g := (guard_eq h u).trans (decide_eq_true outside)
    have eq := skip (not_lt.mpr ((length_le s st).trans outside))
    refine retire (C:=finish_kernel.body)
      (path:=.block 29 [.load src,.load work,.load dst,.load s.dim,.load s.n]
        (.branch true .exit)) (Live.refl rfl) rfl ?_
    exact path%[1,src',work',dst',19,d,1,n,3,congrArg some g,rfl,eq,rfl]
  have inside := Nat.lt_of_not_ge outside
  have g := (guard_eq h u).trans (decide_eq_false outside)
  have status := readStatus inside
  rw [← status_ptr h hd] at status
  have loc (base k : ℕ) (hb : base+2^k*Linear.index u < 2^64) :
      ptr base (off u) k = base+2^k*Linear.index u := by
    rw [off,Linear.offset_eq h.coords_range]
    exact ptr_eq hb
  have out : ptr dst (off u) 3 = dst+8*Linear.index u := loc dst 3 (by omega)
  by_cases ok : st = 0
  case neg =>
    have t := (test_eq hst (show 0 < 2^32 by decide)).trans (decide_eq_false ok)
    have write := store (by rwa [length,ite_eq_right ok])
    rw [value,ite_eq_right ok,← out] at write
    refine retire (C:=finish_kernel.body)
      (path:=.block 29 [.load src,.load work,.load dst,.load s.dim,.load s.n] (.branch false
        (.block 8 [.load st] (.branch false (.block 2 [.store N] (.branch true .exit))))))
      (Live.refl rfl) rfl ?_
    exact path%[1,src',work',dst',19,d,1,n,3,congrArg some g,3,status,4,congrArg some t,
      1,write,rfl,rfl,rfl,rfl]
  have t := (test_eq hst (show 0 < 2^32 by decide)).trans (decide_eq_true ok)
  by_cases tail : s.m*s.n ≤ Linear.index u
  · have bound := (guard_tail h u).trans (decide_eq_true tail)
    have eq := skip (by rw [length,ite_eq_left ok]; exact not_lt.mpr tail)
    refine retire (C:=finish_kernel.body)
      (path:=.block 29 [.load src,.load work,.load dst,.load s.dim,.load s.n] (.branch false
        (.block 8 [.load st] (.branch true (.block 3 [.load s.m] (.branch true .exit))))))
      (Live.refl rfl) rfl ?_
    exact path%[1,src',work',dst',19,d,1,n,3,congrArg some g,3,status,4,congrArg some t,
      m,2,congrArg some bound,rfl,eq,rfl]
  have bound := (guard_tail h u).trans (decide_eq_false tail)
  have lt := Nat.lt_of_not_ge tail
  obtain ⟨ss,ww,hlo,draw,left,more⟩ := inputs ok lt
  have drawPtr : ptr src (off u) 3 = src+8*Linear.index u := loc src 3 ss
  have loPtr : ptr work (off u) 2 = work+4*Linear.index u := loc work 2 ww
  rw [← drawPtr] at draw
  rw [← loPtr] at left
  have write := store (by rwa [length,ite_eq_left ok])
  rw [value,ite_eq_left ok,← out] at write
  have hc : s.corrections < 2^32 := by have := s.corrections_range; omega
  by_cases one : s.corrections = 1
  · have sel := (test_eq hc (show 1 < 2^32 by decide)).trans (decide_eq_true one)
    rw [ite_eq_left one,← centerCode_eq hlo] at write
    refine retire (C:=finish_kernel.body)
      (path:=.block 29 [.load src,.load work,.load dst,.load s.dim,.load s.n] (.branch false
        (.block 8 [.load st] (.branch true (.block 3 [.load s.m] (.branch false
          (.block 6 [.load s.corrections,.load lo] (.branch true (.block 5 [] (.branch true
            (.block 5 [.load x,.store N] .exit)))))))))))
      (Live.refl rfl) rfl ?_
    exact path%[1,src',work',dst',19,d,1,n,3,congrArg some g,3,status,4,congrArg some t,
      m,2,congrArg some bound,c,4,left,congrArg some sel,5,rfl,2,draw,1,write,rfl,rfl,rfl]
  · have sel := (test_eq hc (show 1 < 2^32 by decide)).trans (decide_eq_false one)
    obtain ⟨addr,hhi,right⟩ := more one
    rw [← extra_ptr h addr] at right
    rw [ite_eq_right one,← dualCode_eq hlo hhi] at write
    let P := prog s src work dst heap
    let i8 := (off u <<< 3)%2^64
    let regs : Bindings := [(8,src),(9,work),(29,262148),(33,extend s.n),(42,i8),
      (43,(dst+i8)%2^64),(51,(off u <<< 2)%2^64),(53,lo)]
    have front : Through P u R W P.init (P.env u).start P.init (point 60 regs) := by
      refine through (C:=finish_kernel.body)
        (path:=.block 29 [.load src,.load work,.load dst,.load s.dim,.load s.n] (.branch false
          (.block 8 [.load st] (.branch true (.block 3 [.load s.m] (.branch false
            (.block 6 [.load s.corrections,.load lo] (.branch false (.branch true .stop))))))))) rfl ?_
      exact path%[1,src',work',dst',19,d,1,n,3,congrArg some g,3,status,4,congrArg some t,
        m,2,congrArg some bound,c,4,left,congrArg some sel,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    refine front.retire (C:=finish_kernel.body)
      (path:=.block 27 [.load s.stride,.load hi,.load x,.store N] .exit) (Live.refl rfl) rfl ?_
    exact path%[1,b,5,right,16,draw,1,write,rfl,rfl,rfl]

def result (s : Shape) (src work dst : ℕ) (heap : List Alloc) (st : ℕ)
    (x lo hi : ℕ → ℕ) :=
  Word.paint (prog s src work dst heap).init 6 0 8 (fun i => decide (i < length s st))
    (fun i => value s st (x i) (lo i) (hi i))

/-- Exactly the input buffers needed by a successful correction. In
particular, a failed online sampler need not initialize its scratch words. -/
structure Inputs (s : Shape) (M : Mem) (x lo hi : ℕ → ℕ) : Prop where
  draw : ArrayAt M 3 0 8 (s.m*s.n) x
  main : ArrayAt M 3 s.drawBytes 4 (s.m*s.n) lo
  aux : s.corrections ≠ 1 →
    ArrayAt M 3 (s.drawBytes+4*(s.stride*s.n)) 4 (s.m*s.n) hi

theorem run (h : s.Valid)
    (input : Region heap 3 0 8 (s.m*s.n) src)
    (lower : Region heap 3 s.drawBytes 4 (s.m*s.n) work)
    (upper : Region heap 3 (s.drawBytes+4*(s.stride*s.n)) 4 (s.m*s.n)
      (work+4*(s.stride*s.n)))
    (output : Region heap 6 0 8 s.coords dst)
    (flag : Region heap 6 (8*s.coords) 4 1 (dst+8*s.coords))
    (placed : Placed heap) (adm : (call s src work dst heap).Admits finish_kernel)
    (st : ℕ) (x lo hi : ℕ → ℕ)
    (status : Word.At (prog s src work dst heap).init 6 (8*s.coords) 4 st)
    (before : st = 0 → Inputs s (prog s src work dst heap).init x lo hi) :
    let P := prog s src work dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = result s src work dst heap st x lo hi) (initial P) := by
  let P := prog s src work dst heap
  let act := fun t : Linear.Threads s.coords => Linear.index t < length s st
  let extra := fun (_ : Linear.Threads s.coords) (l : Loc) =>
    Word.Param l ∨ bytes 6 (8*s.coords) 4 l ∨ ∃ i, l = Loc.heap 3 i
  have ord : Ordinary finish_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have hs := input.end_le placed
  have hw := lower.end_le placed
  have hd := flag.end_le placed
  have pos := Nat.mul_pos h.m_range.1 h.n_pos
  have lane (t : Linear.Threads s.coords) (N : Mem)
      (write : act t → N = Word.put P.init 6 (0+8*Linear.index t) 8
        (value s st (x (Linear.index t)) (lo (Linear.index t)) (hi (Linear.index t))))
      (miss : ¬act t → P.init = N) :
      Retired P t (fun l => extra t l ∨ Word.owns act Linear.index 6 0 8 t l)
        (Word.owns act Linear.index 6 0 8 t) P.init (P.env t).start N := by
    refine paths (s:=s) (src:=src) (work:=work) (dst:=dst) (heap:=heap)
      (lo:=lo (Linear.index t)) (hi:=hi (Linear.index t)) (x:=x (Linear.index t))
      h (by omega) (by omega) (by omega) t (fun _ hl => .inl (.inl hl)) status.1 ?_ ?_ ?_ miss
    · intro _
      exact status.load (flag.generic placed adm ord rfl t.1 t.2 (by decide) (i:=0) (by decide))
        (fun _ hl => .inl (.inr (.inl hl)))
    · intro ok lt
      have data := before ok
      have l := data.main _ lt
      refine ⟨input.lt placed (by decide) lt,lower.lt placed (by decide) lt,l.1,
        (data.draw _ lt).load (input.locate adm ord t.1 t.2 (by decide) lt) ?_,
        l.load (lower.locate adm ord t.1 t.2 (by decide) lt) ?_,?_⟩
      · rintro _ ⟨i,_,rfl⟩; exact .inl (.inr (.inr ⟨_,rfl⟩))
      · rintro _ ⟨i,_,rfl⟩; exact .inl (.inr (.inr ⟨_,rfl⟩))
      · intro two
        have r := data.aux two _ lt
        refine ⟨upper.lt placed (by decide) lt,r.1,r.load
          (upper.generic placed adm ord rfl t.1 t.2 (by decide) lt) ?_⟩
        rintro _ ⟨i,_,rfl⟩
        exact .inl (.inr (.inr ⟨_,rfl⟩))
    · intro lt
      rw [write lt]
      exact Word.store _ _ (output.locate adm ord t.1 t.2 (by decide) (lt.trans_le (length_le s st)))
        (fun _ hl => ⟨lt,hl⟩)
  refine Word.grid (act:=act) (idx:=Linear.index) (extra:=extra)
    (C:=finish_kernel.body) (by decide) (fun _ => rfl) (by decide) (by decide)
    (fun _ hi => decide_eq_true hi) ?_ (fun t u _ _ => Linear.unique t u) ?_
    (fun t ht => lane t _ (fun _ => rfl) (fun hn => (hn ht).elim))
    (fun t ht => lane t _ (fun h => (ht h).elim) (fun _ => rfl))
  · intro i hi
    have lt := of_decide_eq_true hi
    obtain ⟨t,eq⟩ := Linear.cover h.coords_range (lt.trans_le (length_le s st))
    exact ⟨t,show Linear.index t < _ from eq.symm ▸ lt,eq⟩
  · rintro t u _ ⟨ht,i,hi,rfl⟩ (⟨_,_,eq⟩|⟨j,hj,eq⟩|⟨_,eq⟩)
    · contradiction
    · have := (Loc.heap.inj eq).2
      have lt : Linear.index t < s.coords := lt_of_lt_of_le ht (length_le s st)
      omega
    · exact (by decide : (6:ℕ) ≠ 3) (Loc.heap.inj eq).1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
