import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttScaleRead

/-! # Inverse scaling and the last strided loop -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Job.scaled (d : Job) (b : Plan) (i : ℕ) :=
  d.twist b.n (d.normalize b.n (d.finalStage b i)) i

theorem normalize (u : Setup b d heap t.1) (hi : i < b.n) :
    let M := d.stageAt b heap b.n.log2
    Through (b.prog heap) t (d.scaleRead b i) blank M (Frame.scale b d t i) M
      (Frame.inverseCopyOut b d t i (b.dst t.1+b.w*i) (d.scaled b i)) := by
  let M := d.stageAt b heap b.n.log2
  have div : Through (b.prog heap) t (d.scaleRead b i) blank M (Frame.scale b d t i) M
      (Frame.divideLengthOut b d t i (b.dst t.1+b.w*i) (d.normalize b.n (d.finalStage b i))) :=
    ((scaleLoad u hi).chain (scaleArgs u i)).chain (divideLength u.args.bound (u.val64 ..)
      (u.root_lt (by omega)) (u.root_lt (by omega)) heap t _ _)
  have load : Through (b.prog heap) t (d.scaleRead b i) blank M
      (Frame.divideLengthOut b d t i (b.dst t.1+b.w*i) (d.normalize b.n (d.finalStage b i))) M
      (Frame.inverseCopyIn b d t i (b.dst t.1+b.w*i) (d.normalize b.n (d.finalStage b i))
        (d.roots i) (d.roots (b.n+i))) := by
    obtain ⟨x,y⟩ := u.roots (t:=t) (R:=d.scaleRead b i) (M:=M) hi
      (fun _ h => u.stays _ _ (.inr h)) (fun _ h => .inl (.inr h))
    refine through (C:=transform_kernel.body)
      (path:=.block 5 [.load (d.roots i),.load (d.roots (b.n+i))] .stop) rfl ?_
    exact path%[2,x,1,y,rfl,rfl,kept% 17]
  exact (div.chain load).chain (inverseCopy u.args.bound (times_lt ..)
    (u.root_lt (by omega)) (u.root_lt (by omega)) heap t i _)

theorem scaleIteration (u : Setup b d heap t.1) (inv : b.inv = true) (hi : i < b.n)
    (s : Thread) (live : Live s (Frame.last b d t i)) :
    ∃ z, Lane (b.prog heap) t (d.scaleRead b i) (d.stageAt b heap b.n.log2) (d.after b heap)
      s z (d.output.cell b.w i) ∧ Live z (Frame.last b d t (i+256)) := by
  have h := u.valid
  rw [Frame.last,ite_eq_left hi] at live
  refine (normalize u hi).send (Sends.thenPure
    (y:=point 502 ((272,i)::Frame.scaling b d t)) ?_ ?_) live
  · have lim := u.dst_lt hi
    have wr := u.write (t:=t) hi (v:=d.result b.w b.n b.inv)
      (fun _ _ => d.result_lt ..) (x:=d.scaled b i) (by
        simp only [Row.result,inv,ite_true,Row.finish,Job.scaled,Job.finalStage])
    write_word b h lim wr 274 341 499 501 (b.dst t.1+b.w*i) (d.scaled b i)
      ((272,i)::Frame.scaling b d t) 11
  · have g := strideGuard h hi (Nat.le_refl b.n)
    rw [Frame.last]
    split
    · rename_i lt
      refine through (C:=transform_kernel.body) (path:=.block 3 [] (.branch true .stop)) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_true lt)),rfl,rfl,
        congrArg some (nextIndex h hi),kept% 10]
    · rename_i ge
      refine through (C:=transform_kernel.body) (path:=.block 3 [] (.branch false .stop)) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_false ge)),rfl,rfl,True.intro]

theorem scaleLane (u : Setup b d heap t.1) (inv : b.inv = true)
    {s : Thread} (live : Live s (Frame.beginLast b d t)) :
    let f := d.output.cell b.w
    ∃ z, Lane (b.prog heap) t (Stride.reads (d.readOnly b) f b.n 256 t.2)
      (d.stageAt b heap b.n.log2) (d.after b heap) s z (Stride.stripe f b.n 256 t.2) ∧
      Live z (point 508 []) := by
  let P := b.prog heap
  let M := d.stageAt b heap b.n.log2
  let N := d.after b heap
  obtain ⟨x,a,hx⟩ := (scaleStart u (M:=M)).receive live N
  obtain ⟨y,k,hy⟩ := u.free.last.loop (P:=P) (t:=t) (M:=M) (N:=N)
    (m:=256) (by decide) (fun i x => Live x (Frame.last b d t i))
    (fun x => Live x (point 506 []))
    (fun i hi => scaleIteration u inv hi) (by
      intro i hi x live
      rwa [Frame.last,ite_eq_right (not_lt.mpr hi)] at live) hx
  have done : Through P t blank blank M (point 506 []) M (point 508 []) := by
    refine through (C:=transform_kernel.body) (path:=.exit) rfl ?_
    exact path%[rfl,rfl,rfl,True.intro]
  obtain ⟨z,last,hz⟩ := done.receive hy N
  exact ⟨z,((a.read (fun _ e => e.elim)).before k).pureEnd last,hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
