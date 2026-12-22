import PE.ExpLUT.Practical.CircuitUniformPortable
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
variable {a b c d e i j m n r u v : A → ℕ}

open Depth (Num Emits Copies)
variable {g : A → List Bin} {f : A → List Ref} {k : A → Kernel}

@[fun_prop] theorem bits_bin : ComputableTidilyInPolyTime Bin.bits encBin encBits := by
  unfold Bin.bits
  exact bitsAppend (bitsAppend (bitsAppend (const _) (unary_pt.comp Bin_a))
    (bitsAppend (bitsAppend (bitsAppend (const _) (truth_pt.comp Bin_fn)) (const _))
      (unary_pt.comp Bin_b))) (bitsAppend (const _) (unary_pt.comp Bin_dst))

theorem emit (p : ComputableTidilyInPolyTime g E encOps) : Emits E g :=
  flatMapToBitsWithInput (f := fun _ => Bin.bits) p (bits_bin.comp (snd _ _))

@[fun_prop] theorem relocate (p : Num E d) (h : ComputableTidilyInPolyTime g E encOps) :
    ComputableTidilyInPolyTime (fun t => (g t).map (Bin.move (d t))) E encOps := by
  apply mapWithInput (f := fun t i => Bin.move (d t) i) h
  unfold Bin.move
  unfold Num at *
  fun_prop

@[fun_prop] theorem offset (p : Num E d) (h : ComputableTidilyInPolyTime f E encRefs) :
    ComputableTidilyInPolyTime (fun t => (f t).map (Ref.move (d t))) E encRefs := by
  apply mapWithInput (f := fun t i => Ref.move (d t) i) h
  unfold Ref.move
  unfold Num at *
  fun_prop

theorem index_eq (xs : List B) (n : ℕ) :
    xs.zipIdx n = xs.zipIdx.map (fun a => (a.1,n+a.2)) := by
  apply List.ext_getElem
  · simp
  intro i h l
  simp [List.getElem_zipIdx]

theorem copies (h : ComputableTidilyInPolyTime f E encRefs) : Copies E f := by
  refine ⟨(length_list _).comp h,?_⟩
  intro v q
  apply emit
  simp only [Depth.copy,index_eq _ (v _),List.map_map,Function.comp_def]
  have w := (ComputableInPolyTime.zipIdx encRef).tidy.comp h
  apply mapWithInput (f := fun t i => Depth.transfer (v t+i.2) i.1) w
  have y : ComputableTidilyInPolyTime (fun b : Option Bool => Recipe.table (fun a _ => b.getD a))
      encLiteral encTruth := of_finite _
  exact makeBin (Ref_addr.comp ((fst _ _).comp (snd _ _))) (Ref_addr.comp ((fst _ _).comp (snd _ _)))
    (y.comp (Ref_lit.comp ((fst _ _).comp (snd _ _))))
    (unary_add.comp (prod (q.comp (fst _ _)) ((snd _ _).comp (snd _ _))))

theorem region (p : Num E a) (q : Num E b) :
    Copies E (fun t => Depth.refs (a t) (b t)) := by
  apply copies
  apply mapWithInput (f := fun t i => Ref.mk (a t+i) none) (range.comp q)
  exact makeRef (unary_add.comp (prod (p.comp (fst _ _)) (snd _ _))) (const none)

theorem invoke (p : Num E d) (q : Num E e) (w : Copies E f)
    (u : ComputableTidilyInPolyTime k E encKernel) :
    Emits E (fun t => Depth.invoke (d t) (e t) (f t) (k t)) := by
  have s := Kernel_flag.comp u
  have y : ComputableTidilyInPolyTime (fun x : Option Bool => Recipe.table fun a b => a && x.getD b)
      encLiteral encTruth := of_finite _
  have o := copies (offset q (Kernel_out.comp u))
  have active : ComputableTidilyInPolyTime
      (fun t => [Depth.accept (d t) ((k t).flag.move (e t))]) E encOps := by
    have yy := y.comp (Ref_lit.comp s)
    exact cons' (makeBin p (unary_add.comp (prod q (Ref_addr.comp s))) yy p)
      (const [])
  exact (((w.cat (Copies.val (const true))).move q).cat (emit (relocate q (Kernel_ops.comp u)))).cat
    ((emit active).cat (o.move (unary_add.comp (prod p (const 1)))))

end ExpLUTSaved.Uniform.Portable
