import SigabaNeoStd.GPU.PTX.Block.Paint
import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.GPU.PTX.Block.Integer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Admitted

/-! Execution of the in-place identity addition in the Gram matrix. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def descriptor (s : Shape) (p : ℕ) : Launch KeyOp :=
  ⟨.identity,(Launch.blocks s.n,s.width,1+s.wideGram.toNat),(256,1,1),[s.packed,p],0⟩

abbrev call (s : Shape) (p : ℕ) (heap : List Alloc) := (descriptor s p).native heap
abbrev grid (s : Shape) := (Launch.blocks s.n,s.width,1+s.wideGram.toNat)
abbrev Threads (s : Shape) := Fin (Lachesis.PTX.vol (grid s)) × Fin 256
abbrev prog (s : Shape) (p : ℕ) (heap : List Alloc) : Machine (Threads s) :=
  (call s p heap).prog identity_kernel

variable {s : Shape} {p : ℕ} {heap : List Alloc} {R W : Loc → Prop}

def x (u : Threads s) := (pos (grid s) u.1).1 * 256 + u.2.val % 256
def col (u : Threads s) := (pos (grid s) u.1).2.1
def limb (u : Threads s) := (pos (grid s) u.1).2.2

private theorem readArgs (h : s.Valid) (hp : p < 2^64) (u : Threads s)
    (allow : ∀ l, Word.Param l → R l) :
    let e := (prog s p heap).env u
    let m := (prog s p heap).init
    Load e R m (.sp .param) 8 524288 p ∧
    Load e R m (.sp .param) 4 262148 s.n ∧
    Load e R m (.sp .param) 4 262160 s.width := by
  have addr : ((prog s p heap).env u).locate (.sp .param) =
      (identity_kernel.vars 0).locate u.1 u.2 .param := rfl
  refine ⟨?_,?_,?_⟩
  · exact Word.param (name:=identity_kernel.params[1].name) (o:=0) (q:=p)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) (by simpa using Nat.mod_eq_of_lt hp)
  · refine Word.param (name:=identity_kernel.params[0].name) (o:=4) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) ?_
    exact (pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt (by
      change s.n < 2^32
      have := h.n_le
      omega))
  · refine Word.param (name:=identity_kernel.params[0].name) (o:=16) (q:=s.packed)
      allow (by unfold Env.elems; rw [addr]; rfl) (fun j => rfl) ?_
    exact (pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt (by
      change s.width < 2^32
      have := h.width_le
      omega))

private theorem fits (h : s.Valid) (u : Threads s) : x u < 2^32 := by
  have hct := Nat.mod_lt u.1.val (show 0 < Launch.blocks s.n by
    unfold Launch.blocks
    have := h.n_pos
    omega)
  change u.1.val % ((s.n+255)/256) * 256 + u.2.val % 256 < 2^32
  unfold Launch.blocks at hct
  have := h.n_le
  omega

private theorem skip (h : s.Valid) (hp : p < 2^64) (u : Threads s)
    (allow : ∀ l, Word.Param l → R l) (out : s.n ≤ x u) :
    let P := prog s p heap
    Retired P u R W P.init (P.env u).start P.init := by
  obtain ⟨ptr,n,_⟩ := readArgs (heap:=heap) h hp u allow
  refine retire (C:=identity_kernel.body)
    (path:=.block 9 [.load p,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  refine ⟨⟨rfl,rfl⟩,ptr,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,n,⟨rfl,rfl⟩,?_,rfl,rfl,rfl⟩
  change some (((if Cmp.ge.on 32 false (x u % 2^32) s.n then (1:ℕ) else 0) != 0) == true) = some true
  have hx := fits h u
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (out.trans_lt hx), Int.ofNat_le,decide_eq_true out]
  rfl

/-- Coefficient number from the start of the first scratch Gram matrix. -/
def index (u : Threads s) :=
  (s.width*limb u*s.width+(s.width+1)*col u)*s.n+x u

def next (z a : ℕ) :=
  if a = (if z = 0 then Shape.main - 1 else Shape.aux - 1) then 0 else (a+1)%2^32

private theorem place (h : s.Valid) (u : Threads s) :
    col u < s.width ∧ limb u < 1+s.wideGram.toNat := by
  refine ⟨Nat.mod_lt _ h.width_pos,?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (show 0 < Launch.blocks s.n by
    unfold Launch.blocks
    have := h.n_pos
    omega) h.width_pos)).2
  rw [Nat.mul_comm]
  exact u.1.isLt

private def cast32 (x : ℕ) := x % 2^32 % 2^64

private theorem ptr_eq (h : s.Valid) (u : Threads s) (hi : x u < s.n)
    (addr : p+4*index u+4 ≤ 2^64) :
    let a := ofInt (2*32) (product 32 false s.width (limb u))
    let b := a * cast32 s.width % 2^64
    let c := (s.width+1) % 2^32 * col u % 2^32
    let d := (b + cast32 c)%2^64 * cast32 s.n % 2^64
    let e := (d + cast32 (x u % 2^32))%2^64
    let f := (e <<< 2)%2^64
    ofInt 64 (((p+f)%2^64:ℕ) + (0:ℤ)) = p+4*index u := by
  obtain ⟨hc,hz⟩ := place h u
  have hw := h.width_le
  have hn := h.n_le
  have hz' : limb u < 2 := hz.trans_le s.limbs_range.2
  have hm : s.width*limb u ≤ 4096*2 := Nat.mul_le_mul hw hz'.le
  have hb : s.width*limb u*s.width ≤ 4096*2*4096 := Nat.mul_le_mul hm hw
  have ha : (s.width+1)*col u ≤ 4097*4096 := Nat.mul_le_mul (by omega) (by omega)
  unfold index at addr ⊢
  have hl : s.width*limb u*s.width + (s.width+1)*col u ≤ 4096*2*4096 + 4097*4096 := by omega
  have hd := Nat.mul_le_mul hl hn
  simp (disch:=omega) only [cast32,product,Bool.false_eq_true,ite_false,add_zero,
    asNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt]
  omega

private theorem update_eq (h : s.Valid) (u : Threads s) {a : ℕ} (ha : a < 2^32) :
    let q := if (if Cmp.eq.on 32 true (limb u) 0 then (1:ℕ) else 0) = 0 then 1811939328 else 2013265920
    (if (if Cmp.eq.on 32 true a q then (1:ℕ) else 0) = 0 then (a+1)%2^32 else 0) = next (limb u) a := by
  have hz : limb u < 2 := (place h u).2.trans_le s.limbs_range.2
  simp only [signed32 (x:=limb u) (y:=0) (by omega) (by decide)]
  by_cases hl : limb u = 0 <;>
    simp [next,hl,
      signed32 ha (y:=2013265920) (by decide),signed32 ha (y:=1811939328) (by decide),
      Shape.main,Shape.aux]

private theorem active (h : s.Valid) (hp : p < 2^64) (u : Threads s)
    (allow : ∀ l, Word.Param l → R l) (hi : x u < s.n)
    {k off a : ℕ} (read : Word.At (prog s p heap).init k off 4 a)
    (canRead : ∀ l, bytes k off 4 l → R l)
    (canWrite : ∀ l, bytes k off 4 l → W l)
    (addr : p+4*index u+4 ≤ 2^64)
    (loc : ((prog s p heap).env u).elems (.sp .global) 4 1 (p+4*index u) =
      some [(List.range 4).map fun j => .heap k (off+j)]) :
    let P := prog s p heap
    Retired P u R W P.init (P.env u).start (Word.put P.init k off 4 (next (limb u) a)) := by
  obtain ⟨ptr,n,w⟩ := readArgs (heap:=heap) h hp u allow
  have addreq := ptr_eq h u hi addr
  have val := update_eq h u read.1
  have read' := read.load loc canRead
  let P := prog s p heap
  let dst := Word.put P.init k off 4 (next (limb u) a)
  have store : Written W P.init dst (Store (P.env u) dst (.sp .global) 4 (p+4*index u) (next (limb u) a)) :=
    Word.store P.init _ loc canWrite
  rw [← addreq] at read' store
  rw [← val] at store
  refine retire (C:=identity_kernel.body)
    (path:=.block 9 [.load p,.load s.n] (.branch false
      (.block 24 [.load s.width,.load a,.store dst] .exit)))
    (Live.refl rfl) rfl ?_
  refine ⟨⟨rfl,rfl⟩,ptr,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,n,⟨rfl,rfl⟩,?_,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,w,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    read',⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,store,rfl,rfl,rfl⟩
  change some (((if Cmp.ge.on 32 false (x u % 2^32) s.n then (1:ℕ) else 0) != 0) == true) = some false
  have hx := fits h u
  have hn : s.n < 2^32 := by have := h.n_le; omega
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hn, Int.ofNat_le,decide_eq_false (not_le.mpr hi)]
  rfl

open Coordinates

def diagonal (s : Shape) (i : ℕ) : Bool :=
  decide (i/s.n%s.width = i/s.n/s.width%s.width ∧
    i/s.n/s.width/s.width < 1+s.wideGram.toNat)

def values (s : Shape) (a : ℕ → ℕ) (i : ℕ) :=
  next (i/s.n/s.width/s.width) (a i)

private theorem index_eq (u : Threads s) :
    index u = s.n*(s.width*(s.width*limb u+col u)+col u)+x u := by
  unfold index
  ring

private theorem decode (h : s.Valid) (u : Threads s) (hi : x u < s.n) :
    index u%s.n = x u ∧ index u/s.n%s.width = col u ∧
    index u/s.n/s.width%s.width = col u ∧ index u/s.n/s.width/s.width = limb u := by
  have hc := (place h u).1
  rw [index_eq]
  simp only [low hi,high hi,low hc,high hc,and_self]

private theorem selected (h : s.Valid) (u : Threads s) (hi : x u < s.n) :
    diagonal s (index u) := by
  have e := decode h u hi
  exact decide_eq_true (by rw [e.2.1,e.2.2.1,e.2.2.2]; exact ⟨rfl,(place h u).2⟩)

private theorem index_lt (h : s.Valid) (u : Threads s) (hi : x u < s.n) :
    index u < s.n*(s.width*(s.width*(1+s.wideGram.toNat))) := by
  obtain ⟨hc,hz⟩ := place h u
  rw [index_eq]
  exact Coordinates.bound hi (Coordinates.bound hc (Coordinates.bound hc hz))

private theorem unique (h : s.Valid) (u v : Threads s) (hu : x u < s.n) (hv : x v < s.n)
    (eq : index u = index v) : u = v := by
  have a := decode h u hu
  have b := decode h v hv
  rw [eq,b.1,b.2.1,b.2.2.1,b.2.2.2] at a
  have ex := a.1
  unfold x at ex
  rw [Nat.mod_eq_of_lt v.2.isLt,Nat.mod_eq_of_lt u.2.isLt] at ex
  have first : (pos (grid s) v.1).1 = (pos (grid s) u.1).1 := by
    have := u.2.isLt
    have := v.2.isLt
    omega
  have coords : pos (grid s) v.1 = pos (grid s) u.1 :=
    Prod.ext first (Prod.ext a.2.1 a.2.2.2)
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [← from_pos (grid s) u.1,← coords,from_pos]
  · omega

private theorem cover (h : s.Valid) (i : ℕ) (hi : diagonal s i) :
    ∃ u : Threads s, x u < s.n ∧ index u = i := by
  obtain ⟨same,hz⟩ := of_decide_eq_true hi
  let k := i%s.n
  let j := i/s.n%s.width
  let z := i/s.n/s.width/s.width
  let p := (k/256,j,z)
  have hk : k < s.n := Nat.mod_lt _ h.n_pos
  have hx : p.1 < (grid s).1 := by change k/256 < (s.n+255)/256; omega
  have hy : p.2.1 < (grid s).2.1 := Nat.mod_lt _ h.width_pos
  let u : Threads s := (⟨linearIndex (grid s) p,volume hx hy hz⟩,⟨k%256,Nat.mod_lt _ (by decide)⟩)
  have coord : pos (grid s) u.1 = p := reconstruct hx hy
  have ex : x u = k := by
    unfold x
    rw [coord]
    change k/256*256 + k%256%256 = k
    omega
  refine ⟨u,ex ▸ hk,?_⟩
  rw [index_eq,ex]
  unfold col limb
  rw [coord]
  change s.n*(s.width*(s.width*z+j)+j)+k = i
  have back : s.width*z+j = i/s.n/s.width := by
    unfold z j
    rw [same,Nat.div_add_mod]
  rw [back]
  unfold j k
  rw [Nat.div_add_mod,Nat.div_add_mod]

private theorem gram_capacity (s : Shape) :
    s.gram 0 + 4*(s.n*(s.width*(s.width*2))) ≤ s.keyBytes := by
  unfold Shape.keyBytes Shape.bound Shape.gram Shape.cells Shape.dim
  rw [show s.row+8*s.coords*s.count+4*(s.width*s.n)*(2*s.m+0*s.width)+
    4*(s.n*(s.width*(s.width*2))) =
      s.row+8*(s.coords*s.count+s.width*s.n*(s.m+s.width)) by ring]
  omega

def result (s : Shape) (p : ℕ) (heap : List Alloc) (a : ℕ → ℕ) :=
  Word.paint (prog s p heap).init 6 (s.gram 0) 4 (diagonal s) (values s a)

/-- A lane reads only its designated word and the immutable launch arguments.
The conclusion fixes every byte on every interleaving, including unchanged
off-diagonal words and all other allocations. -/
theorem run (h : s.Valid) {A : Alloc} (slot : heap[6]? = some A)
    (hp : p = A.base+s.gram 0) (aligned : p%4 = 0)
    (size : s.keyBytes ≤ A.size) (placed : Placed heap)
    (adm : (call s p heap).Admits identity_kernel) (a : ℕ → ℕ)
    (before : ∀ i, diagonal s i → Word.At (prog s p heap).init 6 (s.gram 0+4*i) 4 (a i)) :
    let P := prog s p heap
    Total P 1 (fun x => Ended P x ∧ x.mem = result s p heap a) (initial P) := by
  have hbound := placed.bound A (List.mem_of_getElem? slot)
  have cap := gram_capacity s
  have hp' : p < 2^64 := by
    have := h.cells_range.1
    have hn := h.n_pos
    have hw := h.width_pos
    have : 0 < s.n*(s.width*(s.width*2)) := by positivity
    omega
  refine Word.grid (act:=fun t => x t < s.n) (idx:=index) (extra:=fun _ => Word.Param)
    (C:=identity_kernel.body) (by decide) (fun _ => rfl) (by decide) (by decide)
    (selected h) (cover h) (unique h) ?_ ?_ ?_
  · rintro t u _ ⟨_,i,hi,rfl⟩ ⟨_,_,eq⟩
    contradiction
  · intro t hi
    have cap' : s.gram 0+4*index t+4 ≤ A.size := by
      have small := index_lt h t hi
      have le := Nat.mul_le_mul_left s.n (Nat.mul_le_mul_left s.width
        (Nat.mul_le_mul_left s.width s.limbs_range.2))
      omega
    have loc := globalOfNoGlobals (d:=identity_kernel) (ℓ:=call s p heap) (o:=s.gram 0+4*index t)
      (w:=4) (k:=6) rfl adm t.1 t.2 slot (by decide) (by omega) cap'
    rw [← Nat.add_assoc,← hp] at loc
    have val : values s a (index t) = next (limb t) (a (index t)) := by
      rw [values,(decode h t hi).2.2.2]
    rw [val]
    exact active h hp' t (fun _ => Or.inl) hi (before _ (selected h _ hi))
      (fun _ he => .inr ⟨hi,he⟩) (fun _ he => ⟨hi,he⟩) (by omega) loc
  · intro t hi
    exact skip h hp' t (fun _ => Or.inl) (Nat.le_of_not_lt hi)

theorem resident (h : s.Valid) {A : Alloc} (slot : heap[6]? = some A)
    (hp : p = A.base+s.gram 0) (aligned : p%4 = 0)
    (size : s.keyBytes ≤ A.size) (placed : Placed heap)
    (fit : (descriptor s p).Fits KeyOp.sizes) (a : ℕ → ℕ)
    (before : ∀ i, diagonal s i → Word.At (prog s p heap).init 6 (s.gram 0+4*i) 4 (a i)) :
    Resident identityArt (call s p heap) 1 (Word.snapshot heap (result s p heap a)) := by
  have ready := KeyOp.ready fit placed
  exact ready.resident (run h slot hp aligned size placed ready.admitted a before)
    (Word.handoff heap (Word.paint_ok (Word.initial_ok _ _)))
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
