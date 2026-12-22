import PE.ExpLUT.Practical.CircuitUniformScanCompiler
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
variable {a b c d i j m n r u v : A → ℕ}

open Depth (Num)
variable {x y z : A → Addr} {s : A → Table} {g : A → List Bin} {k : A → Kernel}

@[fun_prop] theorem plus_pt (a : ComputableTidilyInPolyTime x E encAddr) (b : Num E i) :
    ComputableTidilyInPolyTime (fun t => plus (x t) (i t)) E encAddr :=
  prod (unary_add.comp (prod a.fst' b)) a.snd'

@[fun_prop] theorem shift_pt (a : Num E m) (b : Num E n) :
    ComputableTidilyInPolyTime (fun t => shiftA (m t) (n t)) E encAddr :=
  prod a (prod b (const _))

theorem op_pt (a : ComputableTidilyInPolyTime x E encAddr)
    (b : ComputableTidilyInPolyTime y E encAddr) (u : ComputableTidilyInPolyTime s E encTruth)
    (c : ComputableTidilyInPolyTime z E encAddr) :
    ComputableTidilyInPolyTime (fun t => op (x t) (y t) (s t) (z t)) E encCode :=
  cons' (prod (const _) a) (cons' (prod (bitsAppend (bitsAppend (const _) (truth_pt.comp u))
    (const _)) b) (cons' (prod (const _) c) (const [])))

theorem base_pt (a : ComputableTidilyInPolyTime x E encAddr)
    (b : ComputableTidilyInPolyTime g E encOps) :
    ComputableTidilyInPolyTime (fun t => (g t).flatMap (atBase (x t))) E encCode := by
  apply flatMapWithInput (f := fun t => atBase (x t)) b
  have l := a.comp (fst E encBin)
  have r := snd E encBin
  exact op_pt (plus_pt l (Bin_a.comp r)) (plus_pt l (Bin_b.comp r)) (Bin_fn.comp r)
    (plus_pt l (Bin_dst.comp r))

theorem put_pt (o : Assembler.Op) {w : A → Ref} (a : ComputableTidilyInPolyTime x E encAddr)
    (b : ComputableTidilyInPolyTime w E encRef) :
    ComputableTidilyInPolyTime (fun t => put (x t) (w t) o) E encAtom :=
  prod (bitsAppend (const _) (lit_pt.comp (Ref_lit.comp b))) (plus_pt a (Ref_addr.comp b))

theorem pre_pt (a : ComputableTidilyInPolyTime x E encAddr) (b : Num E n) :
    ComputableTidilyInPolyTime (fun t => pre (x t) (n t)) E encCode := by
  apply listAppend' _ (cons' (prod (const _) (plus_pt a b)) (const []))
  apply mapWithInput (f := fun t i => (Op.copy.tag,plus (x t) i)) (range.comp b)
  exact prod (const _) (plus_pt (a.comp (fst _ _)) (snd _ _))

theorem finish_pt (a : ComputableTidilyInPolyTime x E encAddr)
    (b : ComputableTidilyInPolyTime k E encKernel) :
    ComputableTidilyInPolyTime (fun t => finish (x t) (k t)) E encCode := by
  apply listAppend' (listAppend' (base_pt a (Kernel_ops.comp b))
    (cons' (put_pt .guard a (Kernel_flag.comp b)) (const [])))
  apply mapWithInput (f := fun t i => put (x t) i .emit) (Kernel_out.comp b)
  exact put_pt .emit (a.comp (fst _ _)) (snd _ _)

theorem once_pt (a : Num E m) (b : Num E n) (u : ComputableTidilyInPolyTime k E encKernel) :
    ComputableTidilyInPolyTime (fun t => once (m t) (n t) (k t)) E encBook :=
  prod (prod a (prod (const _) b)) (prod (pre_pt (shift_pt a (const _)) b)
    (prod (const _) (finish_pt (const _) u)))

def blit (m : ℕ) (z : Addr) (d : ℕ → Addr) : Code :=
  (List.range m).flatMap fun i => op (d i) (d i) (Recipe.table fun x _ => x) (plus z i)

theorem blit_eq (m : ℕ) (z : Addr) (d : ℕ → Addr) :
    blit m z d = Macro.copies z (fun i : Fin m => d i.val) := by
  have e : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem <;> simp
  unfold blit
  rw [←e,List.flatMap_map]
  rfl

theorem blit_pt {g : A → ℕ → Addr} (a : Num E m)
    (b : ComputableTidilyInPolyTime x E encAddr)
    (w : ComputableTidilyInPolyTime (fun t : A × ℕ => g t.1 t.2) (encPair E encUnary) encAddr) :
    ComputableTidilyInPolyTime (fun t => blit (m t) (x t) (g t)) E encCode := by
  apply flatMapWithInput (f := fun t i =>
    op (g t i) (g t i) (Recipe.table fun x _ => x) (plus (x t) i)) (range.comp a)
  exact op_pt w w (const _) (plus_pt (b.comp (fst _ _)) (snd _ _))

end ExpLUTSaved.Uniform.Portable
