import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionScratch

/-! # Spilling all eleven accumulator words and clearing the low buffer -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def spill (p : Plan) (M : Mem) (x : ℕ) := p.fill (p.fill M 16 11 x) 27 8 0

def ready (p : Plan) := point (p.mode.atSite 642 622)
  (p.mode.atSite [(588,1835072),(589,0)] [(557,p.round),(558,0)] ++
    p.mode.addresses p.work p.count 0)

theorem spill_sum (p : Plan) (M : Mem) (x : ℕ) :
    p.Holds (p.spill M x) 16 11 x :=
  (p.filled M 16 11 x).far (.inl (by decide)) (fun _ _ => 0)

theorem Link.initialize (b : p.Link heap d) (x : ℕ) :
    let M := (p.prog heap).init
    Moves (p.prog heap) lead p.readSet (p.strip 16 19) M (p.spill M x) (p.gate x) p.ready := by
  let M := (p.prog heap).init
  let N := p.spill M x
  have args := b.params lead
  have hc := (p.device heap).code lead
  have f := p.localMemory heap lead
  have q := p.room
  have sum (i : ℕ) (hi : i < 11) :
      Store ((p.prog heap).env lead) N (.sp .local) 4 (1835072+4*i) (Fixed.word x i)
        (p.cell (16+i)) :=
    (p.spill_sum M x).store f (by omega) hi (Nat.mod_eq_of_lt (Fixed.word_lt x i))
  have zero (i : ℕ) (hi : i < 8) :
      Store ((p.prog heap).env lead) N (.sp .local) 4 (1835116+4*i) 0
        (p.cell (27+i)) :=
    (p.filled (p.fill M 16 11 x) 27 8 0).store f (by omega) hi
      (by simp [Fixed.word])
  unfold gate ready
  cases e : p.mode <;> rw [e] at hc
  · refine moves (path:=.read
          (.block 1 [] .stop)
        (.send (p.cell 16) false
        (.send (p.cell 17) false
        (.send (p.cell 18) false
        (.send (p.cell 19) false
        (.send (p.cell 20) false
        (.send (p.cell 21) false
        (.send (p.cell 22) false
        (.send (p.cell 23) false
        (.send (p.cell 24) false
        (.send (p.cell 25) false
        (.send (p.cell 26) false (.read
          (.block 1 [] .stop)
        (.send (p.cell 27) false
        (.send (p.cell 28) false
        (.send (p.cell 29) false
        (.send (p.cell 30) false
        (.send (p.cell 31) false
        (.send (p.cell 32) false
        (.send (p.cell 33) false
        (.send (p.cell 34) false .stop))))))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[1,rfl,sum 0 (by decide),True.intro,sum 1 (by decide),True.intro,sum 2 (by decide),True.intro,
      sum 3 (by decide),True.intro,sum 4 (by decide),True.intro,sum 5 (by decide),True.intro,sum 6 (by decide),
      True.intro,sum 7 (by decide),True.intro,sum 8 (by decide),True.intro,sum 9 (by decide),True.intro,
      sum 10 (by decide),True.intro,1,rfl,zero 0 (by decide),True.intro,zero 1 (by decide),True.intro,
      zero 2 (by decide),True.intro,zero 3 (by decide),True.intro,zero 4 (by decide),True.intro,
      zero 5 (by decide),True.intro,zero 6 (by decide),True.intro,zero 7 (by decide),True.intro,rfl,kept% 8]
  · refine moves (path:=.read
          (.block 1 [.load p.round] .stop)
        (.send (p.cell 16) false
        (.send (p.cell 17) false
        (.send (p.cell 18) false
        (.send (p.cell 19) false
        (.send (p.cell 20) false
        (.send (p.cell 21) false
        (.send (p.cell 22) false
        (.send (p.cell 23) false
        (.send (p.cell 24) false
        (.send (p.cell 25) false
        (.send (p.cell 26) false (.read
          (.block 1 [] .stop)
        (.send (p.cell 27) false
        (.send (p.cell 28) false
        (.send (p.cell 29) false
        (.send (p.cell 30) false
        (.send (p.cell 31) false
        (.send (p.cell 32) false
        (.send (p.cell 33) false
        (.send (p.cell 34) false .stop))))))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[Word.load_param args.round p.param [],rfl,sum 0 (by decide),True.intro,sum 1 (by decide),True.intro,
      sum 2 (by decide),True.intro,sum 3 (by decide),True.intro,sum 4 (by decide),True.intro,sum 5 (by decide),
      True.intro,sum 6 (by decide),True.intro,sum 7 (by decide),True.intro,sum 8 (by decide),True.intro,
      sum 9 (by decide),True.intro,sum 10 (by decide),True.intro,1,rfl,zero 0 (by decide),True.intro,
      zero 1 (by decide),True.intro,zero 2 (by decide),True.intro,zero 3 (by decide),True.intro,
      zero 4 (by decide),True.intro,zero 5 (by decide),True.intro,zero 6 (by decide),True.intro,
      zero 7 (by decide),True.intro,rfl,kept% 13]

theorem Link.postSpill {F : Mem} (b : p.Link heap d)
    (h : p.Post heap (p.spill (p.prog heap).init x) F p.ready) :
    p.Post heap (p.prog heap).init F (p.gate x) := by
  have := p.room
  refine h.pre (b.initialize x) (strip_own (by omega)) ?_
  intro l hr out
  apply (fill_same p _ x (a:=16) (n:=11) l hr ?_).trans (fill_same p _ 0 l hr ?_)
  · rintro h
    obtain ⟨i,hi,h⟩ := strip_iff.mp h
    exact out (strip_iff.mpr ⟨i,by omega,h⟩)
  · rintro h
    obtain ⟨i,hi,h⟩ := strip_iff.mp h
    exact out (strip_iff.mpr ⟨11+i,by omega,by rwa [show 16+(11+i) = 27+i by omega]⟩)
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
