import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteWarp

/-! # The exact global memory written by the white sampler -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Plan
variable {seed : ℕ}

def image (p : Plan) (tape : WordTape) (seed : ℕ) (M : Mem) :=
  Word.put (Word.paint M 3 0 8 (fun i => decide (i < p.s.coords)) (p.word tape))
    3 p.s.drawStatus 4 (p.flag tape seed)

theorem word_lt (p : Plan) (tape : WordTape) (i : ℕ) : p.word tape i < 2^64 :=
  Round.run_lt _ _ _

theorem output (p : Plan) (M : Mem) (tape : WordTape) (seed : ℕ) :
    ArrayAt (p.image tape seed M) 3 0 8 p.s.coords (p.word tape) := by
  intro i hi
  have h := Word.stored M 3 (0+8*i) 8 (p.word tape i)
  rw [Nat.mod_eq_of_lt (show p.word tape i < 2^(8*8) from p.word_lt tape i)] at h
  apply Word.At.put_of
  · exact h.agree fun l m => Word.paint_eq (select:=fun i => decide (i < p.s.coords))
      (decide_eq_true hi) l m
  · intro l m f
    rw [Nat.zero_add] at m
    exact p.clear i hi _ m ((Word.target_owns _).mpr f)

theorem filled (p : Plan) (M : Mem) (tape : WordTape) (seed k : ℕ) :
    p.Filled (p.image tape seed M) k 0 (p.row tape k) := by
  intro i _ hi
  obtain ⟨lt,s⟩ := p.before hi
  have m := p.output M tape seed _ lt
  rw [Nat.zero_add,word,show (k*128+i)/128 = k by omega,show (k*128+i)%128 = i by omega] at m
  exact m

theorem status_word (h : p.s.Valid) (M : Mem) (tape : WordTape) (hs : seed < 2^32) :
    Word.At (p.image tape seed M) 3 p.s.drawStatus 4 (p.flag tape seed) := by
  unfold image
  have ht := flag_lt h tape hs
  have m := Word.stored (Word.paint M 3 0 8 (fun i => decide (i < p.s.coords)) (p.word tape))
    3 p.s.drawStatus 4 (p.flag tape seed)
  rwa [Nat.mod_eq_of_lt (show p.flag tape seed < 2^(8*4) from ht)] at m

theorem preserved (h : p.s.Valid) (M : Mem) (tape : WordTape) (seed : ℕ) (l : Loc)
    (miss : ∀ k < 2*p.blocks, ¬p.remaining k 0 l) (sep : ¬p.status.owns l) :
    p.image tape seed M l = M l := by
  unfold image
  rw [← Word.frame l (mt (Word.target_owns _).mpr sep)]
  apply Word.paint_miss l _ (by decide)
  intro i c e
  have hi := of_decide_eq_true c
  have hk := (p.capacity h).1
  rw [Nat.zero_add] at e
  exact miss (i/128) (by omega) ⟨i%128,Nat.zero_le _,by unfold need; omega,
    by rw [show i/128*128+i%128 = i by omega]; exact e⟩

theorem sameIn (h : p.s.Valid) (M : Mem) (tape : WordTape) (seed : ℕ) (l : Loc)
    (r : p.reads k l) : p.image tape seed M l = M l :=
  preserved h M tape seed l (fun _ _ e => remaining_read e r)
    (fun e => status_read e r)

theorem loaded (f : Input p heap tape M) (seed : ℕ) :
    Input p heap tape (p.image tape seed M) := by
  refine ⟨f.valid,f.placed,f.regions,f.adm,fun l hp => (f.args l hp).trans
    (sameIn (k:=0) f.valid M tape seed l (.inl (.inl hp))).symm,?_⟩
  intro i hi
  apply (f.words i hi).agree
  rintro l ⟨j,hj,rfl⟩
  exact (sameIn (k:=0) f.valid M tape seed _ (.inl (.inr ⟨8*i+j,by omega,by simp⟩))).symm

theorem workspace_writable (p : Plan) (heap : List Alloc) (n : ℕ)
    (h : p.workspace k l) : writable (p.prog heap) n l := by
  obtain ⟨t,_,i,_,j,_,rfl⟩ := h
  rfl

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
