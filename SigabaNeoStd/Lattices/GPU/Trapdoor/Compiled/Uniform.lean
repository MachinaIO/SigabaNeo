import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformStart
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformWrite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformConvert
import SigabaNeoStd.GPU.PTX.Block.Preserve

/-! # Grid execution of the bounded public and secret sampler -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

variable {q : Args} {heap : List Alloc} {R W : Loc → Prop}
  {tape : WordTape} {seed : ℕ} {i : ℕ}

def result (q : Args) (heap : List Alloc) (tape : WordTape) (seed : ℕ) :=
  Word.reported (q.prog heap).init q.count (q.edits tape) 6 q.s.keyStatus seed (q.report tape)

def Prior (q : Args) (M : Mem) (tape : WordTape) :=
  q.tower ≠ 0 → ArrayAt M 6 (q.s.secret 0) 4 q.count
    (fun i => residueOf Shape.main (centered q.s tape i))

theorem first_subset {l : Loc} (a : Word.touches (q.first tape i) l) :
    Word.touches (q.edits tape i) l := by
  obtain ⟨e,he,h⟩ := a
  exact ⟨e,List.mem_append_left _ (List.mem_append_left _ he),h⟩

theorem active (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel) (u : Linear.Threads q.count)
    (allow : ∀ l, q.extra l → R l) (hi : Linear.index u < q.count)
    (can : ∀ l, Word.touches (q.edits tape (Linear.index u)) l → W l)
    (words : ArrayAt (q.prog heap).init 4 0 8 q.s.keyWords (fun j => (tape j).val))
    (prior : q.Prior (q.prog heap).init tape) :
    let P := q.prog heap
    let x := Linear.index u
    Maximum.Local P u q.status R W (Word.patch P.init (q.edits tape x))
      (Maximum.halt P u) P.init (P.env u).start (q.report tape x) := by
  let P := q.prog heap
  let x := Linear.index u
  let es := q.first tape x
  let M := Word.patch P.init es
  have a := arguments h placed r u
  have par : ∀ l, Word.Param l → R l := fun _ p => allow _ (.inl p)
  have front := publicRun (W:=W) h placed r adm u a allow (fun l hl => can l (first_subset hl)) words
  have step := enter (P:=P) (t:=u) (W:=W) rfl a par es h hi
  have write : ∀ l, bytes 3 (0+8*x) 8 l → W l :=
    fun l hl => can l ⟨q.tmp tape x,mem.mpr (.inr (.inr rfl)),hl⟩
  have separate : ∀ l, q.extra l → ¬Word.touches es l :=
    fun l hl he => (h.disjoint hi l (first_subset he)).1 hl
  dsimp only
  by_cases zero : q.tower = 0
  · simp only [ite_eq_left zero] at step
    have more : ArrayAt M 4 0 8 q.s.keyWords (fun j => (tape j).val) := by
      intro j hj
      apply (words j hj).patch_of
      rintro _ ⟨b,hb,rfl⟩
      exact separate _ (.inr (.inl ⟨8*j+b,by omega,by simp⟩))
    have ok : ∀ j < 2, ∀ l, bytes 6 (q.s.secret j+4*x) 4 l → W l := by
      intro j hj l hl
      refine can l ⟨q.limb tape x j,mem.mpr (.inr (.inl ⟨zero,?_⟩)),hl⟩
      exact (show j = 0 ∨ j = 1 by omega).imp (congrArg (q.limb tape x)) (congrArg (q.limb tape x))
    have draw := drawSecret (W:=W) h placed r adm u a allow hi es more
    have out := storeSecret (tape:=tape) h placed r adm a par hi es ok
    have pre := ((front.step step).chain draw).step out
    simp only [report,secretFlag,edits,scratch,ite_eq_left zero,Word.patch,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    exact convert_run h placed r adm hi write pre
  · simp only [ite_eq_right zero] at step
    have same : Word.At M 6 (q.s.secret 0+4*x) 4 (residueOf Shape.main (centered q.s tape x)) := by
      apply (prior zero x hi).patch_of
      rintro _ ⟨b,hb,rfl⟩
      exact separate _ (.inr (.inr ⟨zero,4*x+b,by dsimp only [x]; omega,by rw [Nat.add_assoc]⟩))
    have out := reload (W:=W) h placed r adm a allow hi zero es same
    have pre := (front.step step).step out
    simp only [report,secretFlag,edits,scratch,ite_eq_right zero,Nat.max_zero,Word.patch,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact convert_run h placed r adm hi write pre

theorem inactive (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (u : Linear.Threads q.count) (par : ∀ l, Word.Param l → R l)
    (out : q.count ≤ Linear.index u) :
    let P := q.prog heap
    Retired P u R W P.init (P.env u).start P.init := by
  have a := arguments h placed r u
  have lt := Linear.bounded h.shape.temp_range u
  have start := header_run (W:=W) h u par a
  have step := start.chain (bypass rfl h lt (h.public_le.trans out))
  have lim : q.count < 2^64 := lt_of_le_of_lt out lt
  have g := (congrArg (fun v => taken (bit (Cmp.ge.on 64 false (Linear.index u) v))) h.visits_eq).trans
    ((ge lt lim).trans (decide_eq_true out))
  refine step.retire (C:=uniform_kernel.body)
    (path:=.block 5 [.load q.s.width,.load q.s.n] (.branch true .exit)) (Live.refl rfl) rfl ?_
  exact path%[Word.load_param a.width par [],Word.load_param a.n par [],3,congrArg some g,
    rfl,rfl,rfl]

theorem run (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel)
    (words : ArrayAt (q.prog heap).init 4 0 8 q.s.keyWords (fun j => (tape j).val))
    (prior : q.Prior (q.prog heap).init tape)
    (start : Word.At (q.prog heap).init 6 q.s.keyStatus 4 seed) :
    let P := q.prog heap
    Total P 1 (fun z => Ended P z ∧ z.mem = q.result heap tape seed) (initial P) := by
  refine Word.reported_grid (idx:=Linear.index) (extra:=fun _ => q.extra)
    (C:=uniform_kernel.body) (fun _ => rfl) (by decide) h.shape.temp_range.1 (by decide)
    start (fun i _ => lt_of_le_of_lt (q.report_le tape i) (by decide))
    (fun i _ _ he => allowed i he) (fun _ hi => Linear.cover h.shape.temp_range hi)
    Linear.unique (fun _ hi _ hj => h.exclusive hi hj)
    (fun _ hi _ l hl => (h.disjoint hi l hl).1) (fun _ => q.status_free)
    (fun _ hi l hl => (h.disjoint hi l hl).2) ?_ ?_
  · intro u hi
    exact active h placed r adm u (fun _ he => .inl he) hi (fun _ hl => ⟨hi,hl⟩) words prior
  · exact fun u out => inactive h placed r u (fun _ ha => .inl (.inl ha)) out

theorem after {e : Word.Edit} (h : q.Valid) (hi : i < q.count) (he : e ∈ q.edits tape i) :
    Word.At (q.result heap tape seed) e.slot e.start e.width e.val := by
  refine Word.reported_at hi he ?_ ?_ (fun l hl => (h.disjoint hi l ⟨e,he,hl⟩).2)
  · have hp : 0 < q.m.p := by have := h.modulus.1; omega
    rcases mem.mp he with ⟨_,rfl⟩|⟨_,rfl|rfl⟩|rfl
    · exact (value_lt hp hp).trans h.modulus.2.1
    · exact (residue_lt (p:=Shape.main) (by decide) _).trans (by decide : Shape.main < 2^32)
    · exact (residue_lt (p:=Shape.aux) (by decide) _).trans (by decide : Shape.aux < 2^32)
    · exact (residue_lt hp _).trans h.modulus.2.1
  intro j hj u hu l a b
  obtain rfl := h.exclusive hi hj l ⟨_,he,a⟩ ⟨_,hu,b⟩
  refine ⟨rfl,?_⟩
  obtain ⟨k,hk,rfl⟩ := a
  obtain ⟨v,hv,eq⟩ := b
  have := q.public_end
  have := q.lower_end
  rcases mem.mp he with ⟨x,rfl⟩|⟨_,rfl|rfl⟩|rfl <;>
    rcases mem.mp hu with ⟨y,rfl⟩|⟨_,rfl|rfl⟩|rfl <;> try rfl
  all_goals try have := h.index_lt x
  all_goals try have := h.index_lt y
  all_goals simp only [pub,limb,tmp,Loc.heap.injEq] at hk hv eq <;> omega

theorem after_tmp (h : q.Valid) :
    ArrayAt (q.result heap tape seed) 3 0 8 q.count
      (fun i => residueOf q.m.p (centered q.s tape i)) :=
  fun i hi => after (e:=q.tmp tape i) h hi (mem.mpr (.inr (.inr rfl)))

theorem after_public (h : q.Valid) (hi : i < q.publicCount) :
    Word.At (q.result heap tape seed) 6 (q.s.row+8*q.publicIndex i) 8
      ((publicDraw q.s tape q.m q.tower i).getD 0) :=
  after (e:=q.pub tape i) h (hi.trans_le h.public_le) (mem.mpr (.inl ⟨hi,rfl⟩))

theorem after_secret (h : q.Valid) (firstTower : q.tower = 0) {j : ℕ} (hj : j < 2) :
    ArrayAt (q.result heap tape seed) 6 (q.s.secret j) 4 q.count
      (fun i => residueOf (if j = 0 then Shape.main else Shape.aux) (centered q.s tape i)) := by
  intro i hi
  refine after (e:=q.limb tape i j) h hi (mem.mpr (.inr (.inl ⟨firstTower,?_⟩)))
  exact (show j = 0 ∨ j = 1 by omega).imp (congrArg (q.limb tape i)) (congrArg (q.limb tape i))

theorem after_status (h : q.Valid) (hs : seed < 2^32) :
    Word.At (q.result heap tape seed) 6 q.s.keyStatus 4
      (Word.worst seed q.count (q.report tape)) :=
  Word.reported_status h.shape.temp_range.1 hs
    (fun i _ => lt_of_le_of_lt (q.report_le tape i) (by decide))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
