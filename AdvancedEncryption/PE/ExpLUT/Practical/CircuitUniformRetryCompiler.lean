import PE.ExpLUT.Practical.CircuitUniformLoopCompiler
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
def schedule (m n b : ℕ) (s : Probe) (k : Kernel) (d : ℕ → Addr) (bs : List Bool) : Book :=
  let a := shiftA m b
  let l := plus a (n+1)
  let h := plus l (base m)
  ((m,b,n),pre a n ++ blit (n+1) (plus h m) (plus a) ++ blit m l d,
    blit m h d ++ (attempts m n bs s).flatMap (atBase l),
    blit m h (plus l) ++ finish h (Param.install m n bs k))

theorem schedule_eq {m n : ℕ} (b : ℕ) (s : Test m n) (k : Kernel) (d : ℕ → Addr) (bs : List Bool) :
    schedule m n b (probe s) k d bs =
      book m b (Param.setTest bs s) (Param.install m n bs k) (fun i : Fin m => d i.val) := by
  simp only [schedule,blit_eq,attempts_eq,book]

variable {bs : A → List Bool} {p : A → Probe} {k : A → Kernel}
theorem schedule_pt {loc : A → ℕ → Addr}
    (x : Num E m) (y : Num E n) (z : Num E b)
    (u : ComputableTidilyInPolyTime p E encProbe)
    (v : ComputableTidilyInPolyTime k E encKernel)
    (q : ComputableTidilyInPolyTime (fun t : A × ℕ => loc t.1 t.2) (encPair E encUnary) encAddr)
    (w : ComputableTidilyInPolyTime bs E encBits) :
    ComputableTidilyInPolyTime (fun t => schedule (m t) (n t) (b t) (p t) (k t) (loc t) (bs t))
      E encBook := by
  have a := shift_pt x z
  have r := unary_add.comp (prod y (const 1))
  have l := plus_pt a r
  have h := plus_pt l (unary_add.comp (prod x (const 2)))
  have c := blit_pt (g := fun t => plus (shiftA (m t) (b t))) r (plus_pt h x)
    (plus_pt (a.comp (fst _ _)) (snd _ _))
  have f := blit_pt (g := fun t => plus (plus (shiftA (m t) (b t)) (n t+1))) x h
    (plus_pt (l.comp (fst _ _)) (snd _ _))
  exact prod (prod x (prod z y))
    (prod (listAppend' (listAppend' (pre_pt a y) c) (blit_pt (g := loc) x l q))
      (prod (listAppend' (blit_pt (g := loc) x h q) (base_pt l (attempts_pt x y w u)))
        (listAppend' f (finish_pt h (install_pt x y w v)))))

def indexAddr (front gap i : ℕ) : Addr :=
  if i < front then (i,0,front,gap) else (i,0,0,0)
def rowAddr (front gap col i : ℕ) : Addr :=
  if i < front then (i,0,0,0) else
  if i < front+gap then (i,(i-front)/col*col,col,0) else (i,gap,0,0)

theorem indexAddr_pt (x : Num E a) (y : Num E b) (z : Num E i) :
    ComputableTidilyInPolyTime (fun t => indexAddr (a t) (b t) (i t)) E encAddr :=
  ite_decide (unary_lt' z x) (prod z (prod (const _) (prod x y))) (prod z (const _))

theorem rowAddr_pt (x : Num E a) (y : Num E b) (w : Num E c) (z : Num E i) :
    ComputableTidilyInPolyTime (fun t => rowAddr (a t) (b t) (c t) (i t)) E encAddr := by
  have v := unary_div.comp (prod (unary_sub.comp (prod z x)) w)
  exact ite_decide (unary_lt' z x) (prod z (const _))
    (ite_decide (unary_lt' z (unary_add.comp (prod x y)))
      (prod z (prod (unary_mul.comp (prod v w)) (prod w (const _))))
      (prod z (prod y (const _))))

end ExpLUTSaved.Uniform.Portable
