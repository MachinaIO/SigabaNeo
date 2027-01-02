import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformLayout

/-! # Signed secret coefficients in the current public modulus -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable {q : Args} {heap : List Alloc} {R W : Loc → Prop} {tape : WordTape}
  {u : Linear.Threads q.count} {M : Mem} {a : ℕ}

theorem convert_run (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel)
    (hi : Linear.index u < q.count)
    (can : ∀ l, bytes 3 (0+8*Linear.index u) 8 l → W l)
    (pre : Atomic (q.prog heap) u q.status R W (q.prog heap).init ((q.prog heap).env u).start
      M (q.convert (Linear.index u) (ofInt 32 (centered q.s tape (Linear.index u)))) a) :
    let P := q.prog heap
    Maximum.Local P u q.status R W ((q.tmp tape (Linear.index u)).apply M)
      (Maximum.halt P u) P.init (P.env u).start a := by
  let i := Linear.index u
  let P := q.prog heap
  let after := (q.tmp tape i).apply M
  have ord : Ordinary uniform_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have hw : Written W M after (Store (P.env u) after (.sp .global) 8
      (q.temp+8*Linear.index u) (residueOf q.m.p (centered q.s tape (Linear.index u)))) :=
    Word.store _ _ (r.tmp.locate adm ord u.1 u.2 (show 0 < 8 by decide) hi) can
  have hz := small h.shape tape (Linear.index u)
  have hp : 0 < q.m.p := by have := h.modulus.1; omega
  have hq := h.modulus.2.1
  have lt := r.tmp.lt placed (by decide) hi
  have fit : abs32 (ofInt 32 (centered q.s tape (Linear.index u))) < 2^64 := by
    rw [abs32_eq hz]
    exact Signed.magnitude_lt (by unfold ofInt; omega)
  have atWord : ptr q.temp (Linear.index u) 3 = q.temp+8*Linear.index u := ptr_eq lt
  rw [← atWord,← sign32_eq hz hp hq,← abs32_eq hz] at hw
  have test := narrow_test fit hq
  by_cases short : abs32 (ofInt 32 (centered q.s tape (Linear.index u))) < 2^32 ∧ q.m.p < 2^32
  · rw [← rem32_eq short.1 short.2] at hw
    have g := test.trans (decide_eq_true short)
    refine pre.exit (C:=uniform_kernel.body)
      (path:=.block 7 [] (.branch true (.block 12 [.store after] .exit))) (Live.refl rfl) rfl ?_
    exact path%[7,congrArg some g,2,exact_rem32 _ hp short.2,8,hw,rfl,rfl,rfl]
  · rw [← remU_eq fit hq] at hw
    have g := test.trans (decide_eq_false short)
    refine pre.exit (C:=uniform_kernel.body)
      (path:=.block 7 [] (.branch false (.block 1 [] (.branch true
        (.block 8 [.store after] .exit))))) (Live.refl rfl) rfl ?_
    exact path%[7,congrArg some g,exact_rem 64 _ hp hq,rfl,7,hw,rfl,rfl,rfl]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
