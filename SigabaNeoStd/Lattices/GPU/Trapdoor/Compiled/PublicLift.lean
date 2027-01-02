import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodePublicLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Linear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signed

/-! Conversion of every coefficient of a spherical proposal to one public
CRT limb. All 64-bit words, including noncanonical bit patterns, are allowed. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.PublicLift

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Signed

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def descriptor (s : Shape) (src dst p : ℕ) : Launch SampleOp :=
  Launch.linear .publicLift s.coords [s.packed,src,dst,p]

abbrev call (s : Shape) (src dst p : ℕ) (heap : List Alloc) :=
  (descriptor s src dst p).native heap

abbrev prog (s : Shape) (src dst p : ℕ) (heap : List Alloc) :
    Machine (Linear.Threads s.coords) := (call s src dst p heap).prog public_lift_kernel

variable {s : Shape} {src dst p : ℕ} {heap : List Alloc} {R W : Loc → Prop}

private theorem arguments (h : s.Valid) (hs : src < 2^64) (hd : dst < 2^64) (hp : p < 2^64)
    (u : Linear.Threads s.coords) (allow : ∀ l, Word.Param l → R l) :
    let e := (prog s src dst p heap).env u
    let m := (prog s src dst p heap).init
    Load e R m (.sp .param) 8 524288 src ∧
    Load e R m (.sp .param) 8 786432 dst ∧
    Load e R m (.sp .param) 8 1048576 p ∧
    Load e R m (.sp .param) 4 262164 s.dim ∧
    Load e R m (.sp .param) 4 262148 s.n := by
  have addr : ((prog s src dst p heap).env u).locate (.sp .param) =
      (public_lift_kernel.vars 0).locate u.1 u.2 .param := rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=public_lift_kernel.params[1].name) (o:=0) (q:=src)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=public_lift_kernel.params[2].name) (o:=0) (q:=dst)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=public_lift_kernel.params[3].name) (o:=0) (q:=p)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hp)
  · exact Word.param (name:=public_lift_kernel.params[0].name) (o:=20) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h.dim))
  · have hn : s.n < 2^32 := by have := h.n_le; omega
    exact Word.param (name:=public_lift_kernel.params[0].name) (o:=4) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))

private def off (u : Linear.Threads s.coords) := Linear.offset (Linear.dims s.coords) u.1 u.2

private theorem guard_eq (h : s.Valid) (u : Linear.Threads s.coords) :
    taken (bit (Cmp.ge.on 64 false (off u) (wide s.n s.dim))) = decide (s.coords ≤ Linear.index u) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.coords < 2^64 := by have := h.coords_range; omega
  rw [off,Linear.offset_eq h.coords_range,wide_eq hn h.dim,Nat.mul_comm s.n]
  exact IntOp.ge (Linear.bounded h.coords_range u) hc

private theorem skip (h : s.Valid) (hs : src < 2^64) (hd : dst < 2^64) (hp : p < 2^64)
    (u : Linear.Threads s.coords) (allow : ∀ l, Word.Param l → R l)
    (out : s.coords ≤ Linear.index u) :
    let P := prog s src dst p heap
    Retired P u R W P.init (P.env u).start P.init := by
  obtain ⟨src',dst',p',d,n⟩ := arguments (heap:=heap) h hs hd hp u allow
  have g := (guard_eq h u).trans (decide_eq_true out)
  refine retire (C:=public_lift_kernel.body)
    (path:=.block 25 [.load src,.load dst,.load p,.load s.dim,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  exact ⟨src',dst',p',⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,d,n,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,congrArg some g,rfl,rfl,rfl⟩

private theorem active (h : s.Valid) (hp : 0 < p) (hp' : p < 2^64)
    (u : Linear.Threads s.coords) (allow : ∀ l, Word.Param l → R l)
    (hi : Linear.index u < s.coords) {v : ℕ} (hv : v < 2^64)
    (hl : src+8*Linear.index u < 2^64) (hr : dst+8*Linear.index u < 2^64)
    (load : Load ((prog s src dst p heap).env u) R (prog s src dst p heap).init
      (.sp .global) 8 (src+8*Linear.index u) v)
    {N : Mem} (store : Written W (prog s src dst p heap).init N
      (Store ((prog s src dst p heap).env u) N (.sp .global) 8 (dst+8*Linear.index u) (residue p v))) :
    let P := prog s src dst p heap
    Retired P u R W P.init (P.env u).start N := by
  let P := prog s src dst p heap
  obtain ⟨src',dst',p',d,n⟩ := arguments (heap:=heap) h (src:=src) (dst:=dst)
    (by omega) (by omega) hp' u allow
  have g := (guard_eq h u).trans (decide_eq_false (not_le.mpr hi))
  have loc (b : ℕ) (hb : b+8*Linear.index u < 2^64) : ptr b (off u) 3 = b+8*Linear.index u := by
    rw [off,Linear.offset_eq h.coords_range]
    exact ptr_eq hb
  rw [← loc src hl] at load
  rw [← loc dst hr,← correctSign_eq hv hp hp'] at store
  have ha : absolute v < 2^64 := by rw [absolute_eq hv]; exact magnitude_lt hv
  have use32 := narrow_test ha hp'
  rw [← absolute_eq hv] at store
  by_cases small : absolute v < 2^32 ∧ p < 2^32
  · have test := use32.trans (decide_eq_true small)
    rw [← down_rem small.1 hp small.2] at store
    have rem := exact_rem 32 (narrow (absolute v)) hp small.2
    have rem' : Exact (.rem 32 false) 2 [narrow (absolute v),narrow p] :=
      (narrow_eq small.2).symm ▸ rem
    refine retire (C:=public_lift_kernel.body)
      (path:=.block 25 [.load src,.load dst,.load p,.load s.dim,.load s.n] (.branch false
        (.block 9 [.load v] (.branch true (.block 12 [.store N] .exit)))))
      (Live.refl rfl) rfl ?_
    exact ⟨src',dst',p',⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,d,n,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,congrArg some g,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,load,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,congrArg some test,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rem',
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,store,rfl,rfl,rfl⟩
  · have test := use32.trans (decide_eq_false small)
    have res : absolute v%2^64%(p%2^64) = absolute v%p := by
      rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hp']
    rw [← res] at store
    have rem := exact_rem 64 (absolute v) hp hp'
    refine retire (C:=public_lift_kernel.body)
      (path:=.block 25 [.load src,.load dst,.load p,.load s.dim,.load s.n] (.branch false
        (.block 9 [.load v] (.branch false (.block 1 [] (.branch true (.block 8 [.store N] .exit)))))))
      (Live.refl rfl) rfl ?_
    exact ⟨src',dst',p',⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,d,n,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,congrArg some g,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,load,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,congrArg some test,rem,rfl,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,store,rfl,rfl,rfl⟩

def result (s : Shape) (src dst p : ℕ) (heap : List Alloc) (v : ℕ → ℕ) :=
  Word.paint (prog s src dst p heap).init 3 s.drawBytes 8 (fun i => decide (i < s.coords))
    (fun i => residue p (v i))

/-- The workspace starts after the complete proposal record. In particular
it cannot overlap an eight-byte input word, even at the last coordinate. -/
private theorem separate (s : Shape) : 8*s.coords ≤ s.drawBytes := by
  unfold Shape.drawBytes Shape.drawStatus Shape.v
  omega

theorem run (h : s.Valid) (hp : 0 < p) (hp' : p < 2^64)
    (input : Region heap 3 0 8 s.coords src)
    (output : Region heap 3 s.drawBytes 8 s.coords dst)
    (placed : Placed heap) (adm : (call s src dst p heap).Admits public_lift_kernel)
    (v : ℕ → ℕ) (before : ArrayAt (prog s src dst p heap).init 3 0 8 s.coords v) :
    let P := prog s src dst p heap
    Total P 1 (fun x => Ended P x ∧ x.mem = result s src dst p heap v) (initial P) := by
  let P := prog s src dst p heap
  let extra := fun (_ : Linear.Threads s.coords) (l : Loc) =>
    Word.Param l ∨ bytes 3 0 (8*s.coords) l
  have ord : Ordinary public_lift_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have hs := input.end_le placed
  have hd := output.end_le placed
  have hc := h.coords_range
  refine Word.grid (act:=fun t => Linear.index t < s.coords) (idx:=Linear.index)
    (extra:=extra) (C:=public_lift_kernel.body) (by decide) (fun _ => rfl) (by decide)
    (by decide) (fun _ hi => decide_eq_true hi) ?_ (fun t u _ _ => Linear.unique t u) ?_ ?_ ?_
  · intro i hi
    obtain ⟨t,ht⟩ := Linear.cover hc (of_decide_eq_true hi)
    exact ⟨t,ht.symm ▸ of_decide_eq_true hi,ht⟩
  · rintro t u _ ⟨_,i,_,rfl⟩ (⟨_,_,eq⟩|⟨j,hj,eq⟩)
    · contradiction
    have := (Loc.heap.inj eq).2
    have := separate s
    omega
  · intro t hi
    have word := before (Linear.index t) hi
    have loc := input.locate adm ord t.1 t.2 (by decide) hi
    have loc' := output.locate adm ord t.1 t.2 (by decide) hi
    refine active h hp hp' t (fun l hl => .inl (.inl hl)) hi word.1
      (input.lt placed (by decide) hi) (output.lt placed (by decide) hi)
      (word.load loc ?_) (Word.store P.init _ loc' (fun _ hl => ⟨hi,hl⟩))
    rintro _ ⟨j,hj,rfl⟩
    exact .inl (.inr ⟨8*Linear.index t+j,by omega,by simp⟩)
  · intro t ht
    exact skip h (by omega) (by omega) hp' t (fun _ hl => .inl (.inl hl)) (Nat.le_of_not_lt ht)

/-- The public limb of the output is the ordinary integer residue of the
two's-complement input. -/
theorem after (hp : 0 < p) (hp' : p < 2^64)
    (v : ℕ → ℕ) (before : ArrayAt (prog s src dst p heap).init 3 0 8 s.coords v) :
    ArrayAt (result s src dst p heap v) 3 s.drawBytes 8 s.coords
      (fun i => (toInt 64 (v i) % (p:ℤ)).toNat) := by
  intro i hi
  have hv : v i < 2^64 := (before i hi).1
  dsimp only
  rw [← residue_eq hv hp]
  have hr : residue p (v i) < 2^64 := by
    have := Nat.mod_lt (magnitude (v i)) hp
    simp only [residue]
    split <;> omega
  refine ⟨hr,fun j hj => ?_⟩
  unfold result
  rw [← Word.paint_eq (i:=i) (decide_eq_true hi) _ ⟨j,hj,rfl⟩]
  exact Word.hit _ _ _ _ _ hj

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.PublicLift
