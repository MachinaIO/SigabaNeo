import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformPublic

/-! The public prefix of the key generation grid. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

def header (q : Args) (i : ℕ) :=
  point 32 ((42,bit (Cmp.lt.on 64 false i q.publicCount))::(40,q.s.n)::q.saved i)

private def divided (q : Args) (i : ℕ) :=
  point 48 ((45,i/q.s.n)::(47,i%q.s.n)::(40,q.s.n)::q.saved i)

variable {q : Args} {heap : List Alloc} {R W : Loc → Prop} {i : ℕ} {tape : WordTape}

theorem header_run (h : q.Valid) (u : Linear.Threads q.count) (allow : ∀ l, Word.Param l → R l)
    (a : Parameters q ((q.prog heap).env u) (q.prog heap).init) :
    let P := q.prog heap
    Through P u R W P.init (P.env u).start P.init (q.header (Linear.index u)) := by
  have index := Linear.offset_eq h.shape.temp_range u
  have wide := wide_eq h.n32 h.shape.m_range.2
  have mul := wide.trans (Nat.mul_comm q.s.n q.s.m)
  have guard := congrArg₂ (fun x y => bit (Cmp.lt.on 64 false x y)) index mul
  refine through (C:=uniform_kernel.body)
    (path:=.block 32 [.vector [q.tower,q.s.length q.m],.vector [q.m.p,q.m.psi],
      .load q.key,.load q.coins,.load q.temp,.vector [q.s.m,q.s.sampling.radius],
      .vector [q.s.sampling.publicTrials,q.s.sampling.secretTrials],.load q.s.n] .stop) rfl ?_
  exact path%[1,rfl,Word.vector_param a.tag allow [],rfl,Word.vector_param a.modulus allow [],
    Word.load_param a.key allow [],Word.load_param a.coins allow [],Word.load_param a.temp allow [],
    20,rfl,Word.vector_param a.opts allow [],rfl,Word.vector_param a.trials allow [],
    Word.load_param a.n allow [],3,rfl,rfl,congrArg some guard,congrArg some (extend_eq h.n32),
    rfl,rfl,rfl,rfl,rfl,congrArg some index,rfl,rfl,rfl,rfl,rfl,congrArg some wide,True.intro]

section
variable {T : Type} {P : Machine T} {t : T} (code : (P.env t).code = uniform_kernel.body)

include code

theorem bypass (h : q.Valid) (lt : i < 2^64) (out : q.publicCount ≤ i) :
    Through P t R W P.init (q.header i) P.init (q.resume i) := by
  have g := (test_eq lt h.public32).trans (decide_eq_false (not_lt.mpr out))
  refine through (path:=.branch false (.branch true .stop)) code ?_
  exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro]

private theorem divide (h : q.Valid) (hi : i < q.publicCount) :
    Through P t R W P.init (q.header i) P.init (q.divided i) := by
  have hx := hi.trans h.public32
  have g := (test_eq hx h.public32).trans (decide_eq_true hi)
  have hn := h.shape.n_pos
  by_cases lt : i < 2^32
  · have cmp := (highWord_test hx).trans (decide_eq_true lt)
    have rem : extend (rest 32 (narrow i) (narrow q.s.n)) = i%q.s.n := by
      rw [narrow_eq lt,narrow_eq h.n32,rest_eq lt h.n32,extend_eq ((Nat.mod_lt _ hn).trans h.n32)]
    refine through (path:=.branch true (.block 2 [] (.branch true (.block 7 [] .stop)))) code ?_
    exact path%[congrArg some g,2,congrArg some cmp,2,exact_div32 _ hn h.n32,4,rfl,rfl,
      congrArg some (div32_eq lt h.n32),congrArg some rem,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]
  · have cmp := (highWord_test hx).trans (decide_eq_false lt)
    have hn' : q.s.n < 2^64 := by have := h.n32; omega
    refine through (path:=.branch true (.block 2 [] (.branch false
      (.block 3 [] (.branch true .stop))))) code ?_
    exact path%[congrArg some g,2,congrArg some cmp,exact_div 64 _ hn hn',2,rfl,rfl,rfl,
      congrArg some (quot_eq hx hn'),congrArg some (rest_eq hx hn'),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]

theorem beginPublic (h : q.Valid) (hi : i < q.publicCount)
    (a : Parameters q (P.env t) P.init) (allow : ∀ l, Word.Param l → R l)
    (lt : q.key+q.s.keyStatus < 2^64) :
    Through P t R W P.init (q.header i) P.init (Public.top q i 0) := by
  have ht := h.shape.sampling.publicTrials
  have g := (eq32_iff h.ta32 (by decide : 0 < 2^32)).trans (decide_eq_false ht.ne')
  have big : 1 < q.m.p := by have := h.modulus.1; omega
  have odd := h.modulus.2.2.1.odd_of_ne_two (by have := h.modulus.1; omega)
  have threshold := stopCode_eq big h.modulus.2.1 odd
  have offset := (congrArg (statusCode q.s q.key) (extend_eq h.c32)).trans (h.status_eq lt)
  refine (divide code h hi).chain ?_
  refine through (path:=.block 31 [.vector [q.s.count,q.s.digits],.load q.s.count,
    .vector [q.s.width,q.s.dim],.load q.s.dim] (.branch false (.block 4 [] .stop))) code ?_
  exact path%[rfl,Word.vector_param a.shape allow [],8,Word.load_param a.count allow [],6,
    rfl,Word.vector_param a.dimensions allow [],6,Word.load_param a.dim allow [],7,
    congrArg some g,1,exact_rem 64 _ (Nat.zero_lt_of_lt big) h.modulus.2.1,2,rfl,rfl,
    rfl,congrArg some (h.base_eq hi),congrArg some threshold,congrArg some offset,
    congrArg some (h.index_eq hi),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro]
end

theorem publicRun (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel) (u : Linear.Threads q.count)
    (a : Parameters q ((q.prog heap).env u) (q.prog heap).init)
    (allow : ∀ l, q.extra l → R l)
    (can : ∀ l, Word.touches (q.first tape (Linear.index u)) l → W l)
    (words : ArrayAt (q.prog heap).init 4 0 8 q.s.keyWords (fun j => (tape j).val)) :
    let P := q.prog heap
    let i := Linear.index u
    Atomic P u q.status R W P.init (P.env u).start (Word.patch P.init (q.first tape i))
      (q.resume i) (q.publicFlag tape i) := by
  let P := q.prog heap
  let i := Linear.index u
  have par : ∀ l, Word.Param l → R l := fun _ h => allow _ (.inl h)
  have front := header_run (W:=W) h u par a
  dsimp only [first,publicFlag]
  by_cases hi : Linear.index u < q.publicCount
  · simp only [ite_eq_left hi]
    obtain ⟨addr,lt⟩ := r.target placed adm u
    have hp : 1 < q.m.p := by have := h.modulus.1; omega
    have ok := r.scan placed adm u allow words (h.public_bound hi) h.shape.sampling.publicTrials
      h.ta32 hp h.modulus.2.1 (h.modulus.2.2.1.odd_of_ne_two (by have := h.modulus.1; omega))
    have enter := front.chain (beginPublic rfl h hi a par lt)
    have draw := enter.before (Public.run q i rfl ok addr lt)
    have ix := h.index_lt hi
    let after := (q.pub tape i).apply P.init
    have put : Written W P.init after (Store (P.env u) after .generic 8
        (q.key+q.s.row+8*q.publicIndex i) ((publicDraw q.s tape q.m q.tower i).getD 0)) :=
      Word.store _ _ (r.row.generic placed adm ordinary rfl u.1 u.2 (show 0 < 8 by decide) ix)
        (fun l hl => can l ⟨q.pub tape i,by simp [first,hi,i],hl⟩)
    dsimp only [i] at put
    rw [← h.pub_eq (r.row.lt placed (by decide) ix)] at put
    refine draw.step (through (C:=uniform_kernel.body)
      (path:=.block 12 [.load q.s.count,.load q.s.n,.store after] .stop) rfl ?_)
    exact path%[Word.load_param a.count par [],3,Word.load_param a.n par [],6,put,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro]
  · simp only [ite_eq_right hi]
    exact (front.chain (bypass rfl h (Linear.bounded h.shape.temp_range u) (not_lt.mp hi))).atomic

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
