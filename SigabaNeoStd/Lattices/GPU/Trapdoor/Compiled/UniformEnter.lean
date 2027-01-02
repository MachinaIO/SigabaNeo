import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformSecret

/-! # Selection of the first tower and reservation of the secret tail -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 5500000

def select (q : Args) (i : ℕ) (pc : ℕ) := point pc ((117,q.s.n)::q.saved i)

variable {q : Args} {heap : List Alloc} {R W : Loc → Prop} {i : ℕ} {tape : WordTape}

section
variable {T : Type} {P : Machine T} {t : T} (code : (P.env t).code = uniform_kernel.body)
  (a : Parameters q (P.env t) P.init) (allow : ∀ l, Word.Param l → R l) (es : List Word.Edit)

include code a allow

theorem enter (h : q.Valid) (hi : i < q.count) :
    let M := Word.patch P.init es
    Through P t R W M (q.resume i) M (q.select i (if q.tower = 0 then 149 else 127)) := by
  have lim : q.count < 2^64 := h.shape.temp_range.2.trans (by decide : 2^61 < (2:ℕ)^64)
  have size := h.visits_eq
  have g := (congrArg (fun v => taken (bit (Cmp.ge.on 64 false i v))) size).trans
    ((ge (hi.trans lim) lim).trans (decide_eq_false (not_le.mpr hi)))
  by_cases first : q.tower = 0
  · dsimp only
    rw [ite_eq_left first]
    have check := (isZero32_eq h.a32).trans (decide_eq_true first)
    refine through (path:=.block 5 [.load q.s.width,.load q.s.n] (.branch false
      (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[Word.load_param a.width allow es,Word.load_param a.n allow es,3,congrArg some g,
      1,congrArg some check,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]
  · dsimp only
    rw [ite_eq_right first]
    have check := (isZero32_eq h.a32).trans (decide_eq_false first)
    refine through (path:=.block 5 [.load q.s.width,.load q.s.n] (.branch false
      (.block 1 [] (.branch false .stop)))) code ?_
    exact path%[Word.load_param a.width allow es,Word.load_param a.n allow es,3,congrArg some g,
      1,congrArg some check,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]

private theorem secretBegin (h : q.Valid) (hi : i < q.count) (nz : q.s.sampling.radius ≠ 0)
    (lt : q.key+q.s.keyStatus < 2^64) :
    let M := Word.patch P.init es
    Through P t R W M (q.select i 149) M (Secret.top q i 0) := by
  have g := (isZero32_eq h.r32).trans (decide_eq_false nz)
  have tt := (eq32_iff h.tt32 (by decide : 0 < 2^32)).trans
    (decide_eq_false h.shape.sampling.secretTrials.ne')
  have hp : 1 < width q.s := by unfold width; omega
  have odd : Odd (width q.s) := ⟨q.s.sampling.radius,rfl⟩
  have cvt := codeWidth_eq h.shape
  have bound : codeWidth q.s < 2^64 := by rw [cvt]; have := h.width32; omega
  have rem := exact_rem 64 18446744073709551615 (show 0 < codeWidth q.s by omega) bound
  have lim := (congrArg stopCode cvt).trans (stopCode_eq hp (by omega) odd)
  refine through (path:=.block 1 [] (.branch false (.block 35
    [.load q.s.count,.vector [q.s.count,q.s.digits],.vector [q.s.width,q.s.dim],.load q.s.dim]
    (.branch false (.block 1 [] .stop))))) code ?_
  exact path%[1,congrArg some g,Word.load_param a.count allow es,3,
    rfl,Word.vector_param a.shape allow es,6,rfl,Word.vector_param a.dimensions allow es,5,
    Word.load_param a.dim allow es,8,rem,8,congrArg some tt,1,rfl,rfl,
    rfl,congrArg some (h.tail_eq hi),congrArg some lim,congrArg some (h.status_eq lt),
    rfl,rfl,congrArg some cvt,congrArg some (extend_eq h.r32),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

omit a allow in
private theorem singleton_run (h : q.Valid) (tape : WordTape) (i : ℕ) (zero : q.s.sampling.radius = 0) :
    let M := Word.patch P.init es
    Atomic P t q.status R W M (q.select i 149) M (q.center i (ofInt 32 (centered q.s tape i)))
      (flag (secret q.s tape i)) := by
  have g := (isZero32_eq h.r32).trans (decide_eq_true zero)
  have z : centered q.s tape i = 0 := by
    rw [centered,singleton h.shape zero,zero]
    rfl
  dsimp only
  rw [singleton h.shape zero,z]
  refine Through.atomic (through (path:=.block 1 [] (.branch true
    (.block 1 [] (.branch true .stop)))) code ?_)
  exact path%[1,congrArg some g,1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end

theorem drawSecret (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel) (u : Linear.Threads q.count)
    (a : Parameters q ((q.prog heap).env u) (q.prog heap).init)
    (allow : ∀ l, q.extra l → R l) (hi : Linear.index u < q.count) (es : List Word.Edit)
    (words : ArrayAt (Word.patch (q.prog heap).init es) 4 0 8 q.s.keyWords (fun j => (tape j).val)) :
    let P := q.prog heap
    let M := Word.patch P.init es
    let i := Linear.index u
    Atomic P u q.status R W M (q.select i 149) M (q.center i (ofInt 32 (centered q.s tape i)))
      (flag (secret q.s tape i)) := by
  let i := Linear.index u
  by_cases zero : q.s.sampling.radius = 0
  · exact singleton_run rfl es h tape i zero
  obtain ⟨addr,lt⟩ := r.target placed adm u
  have hp : 1 < width q.s := by unfold width; omega
  have lim : width q.s < 2^64 := by have := h.width32; omega
  have ok := r.scan placed adm u allow words (secret_bound hi) h.shape.sampling.secretTrials
    h.tt32 hp lim ⟨q.s.sampling.radius,rfl⟩
  have head := secretBegin (P:=q.prog heap) (t:=u) (W:=W) rfl a (fun _ h => allow _ (.inl h)) es h hi zero lt
  have draw := head.before (Secret.run q i h.shape.sampling.radius rfl ok addr lt)
  dsimp only
  rw [← centerDraw h.shape]
  refine draw.step (through (C:=uniform_kernel.body) (path:=.block 2 [] .stop) rfl ?_)
  exact path%[2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
