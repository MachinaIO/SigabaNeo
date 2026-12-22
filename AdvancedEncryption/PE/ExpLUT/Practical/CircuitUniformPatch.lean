import PE.ExpLUT.Practical.CircuitUniformInstall

/-! The patcher consumes a raw bit string, not a gate description.
It computes the addresses and truth tables of all constant stores. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FinitePE
open ExpLUTSaved.EncNet (Frame padded)
open ExpLUTSaved.Uniform.Batch (Mem Bin Kernel Initial exec Ref Test Correct)
variable {α β : Type} {m n u v r : ℕ}

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Batch (once)

theorem load_eq (z : ℕ) (bs : List Bool) :
    load z bs = (List.range bs.length).map (fun i => constant (z+i) (bs.getD i false)) := by
  apply List.ext_getElem
  · simp [load]
  intro i hi hj
  have h : i < bs.length := by simpa using hj
  simp [load,List.getD,h]

def seed (a : Addr) (z : ℕ) (bs : List Bool) := (load z bs).flatMap (atBase a)

theorem store_pt (a : Addr) (z : ℕ) (b : Bool) : ComputableTidilyInPolyTime
    (fun i => atBase a (constant (z+i) b)) encUnary encCode := by
  have k : ComputableTidilyInPolyTime (fun i => plus a (z+i)) encUnary encAddr :=
    prod (unary_add.comp (prod (const a.1) (unary_add.comp (prod (const z) id'))))
      (const a.2)
  simp only [atBase,constant,op]
  exact cons' (const _) (cons' (const _) (cons' (prod (const _) k) (const [])))

theorem seed_pt (a : Addr) (z : ℕ) :
    ComputableTidilyInPolyTime (seed a z) encBits encCode := by
  have e : seed a z = fun bs => (List.range bs.length).flatMap (fun i =>
      if bs.getD i false then atBase a (constant (z+i) true)
      else atBase a (constant (z+i) false)) := by
    funext bs
    simp only [seed,load_eq,List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    cases bs.getD i false <;> rfl
  rw [e]
  apply flatMapWithInput (encA := encUnary)
  · exact range.comp length_bits
  · have t : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => x.2)
        (encPair encBits encUnary) encUnary := by fun_prop
    exact (bitsGetD false).cond ((store_pt a z true).comp t) ((store_pt a z false).comp t)

theorem finish_install (a : Addr) (m n : ℕ) (k : Kernel) (bs : List Bool) :
    finish a (install m n bs k) = seed a (m+n+1) bs ++ finish a k := by
  simp [finish,install,seed,List.append_assoc]

theorem finish_pt (a : Addr) (m n : ℕ) (k : Kernel) :
    ComputableTidilyInPolyTime (fun bs => finish a (install m n bs k)) encBits encCode := by
  simp only [finish_install]
  exact listAppend' (seed_pt _ _) (const _)

theorem once_pt (m n : ℕ) (k : Kernel) :
    ComputableTidilyInPolyTime (fun bs => once m n (install m n bs k)) encBits encBook :=
  prod (const _) (prod (const _) (prod (const _) (finish_pt _ _ _ _)))

theorem book_pt (b : ℕ) (d : Fin m → Addr) (p : Test m n) (k : Kernel) :
    ComputableTidilyInPolyTime (fun bs => book m b p (install m n bs k) d) encBits encBook :=
  prod (const _) (prod (const _) (prod (const _) (listAppend' (const _) (finish_pt _ _ _ _))))

def setTest (bs : List Bool) (p : Test m n) : Test m n :=
  {p with ops := load (m+n+1) bs ++ p.ops}

theorem loop_install (a : Addr) (bs : List Bool) (p : Test m n) :
    (setTest bs p).loop.flatMap (atBase a) =
      seed (plus a (Batch.base m)) (m+n+1) bs ++ p.loop.flatMap (atBase a) := by
  have e : (fun x => atBase a (Bin.move (Batch.base m) x)) = atBase (plus a (Batch.base m)) := by
    funext x
    simp [atBase,Bin.move,Batch.Macro.plus,Nat.add_assoc]
  simp only [setTest,Test.loop,List.map_append,List.flatMap_append,List.flatMap_map,
    List.append_assoc,e,seed]

theorem both_pt (b : ℕ) (d : Fin m → Addr) (p : Test m n) (k : Kernel) :
    ComputableTidilyInPolyTime (fun bs => book m b (setTest bs p) (install m n bs k) d)
      encBits encBook := by
  unfold book
  simp only [loop_install]
  exact prod (const _) (prod (const _)
    (prod (listAppend' (const _) (listAppend' (seed_pt _ _) (const _)))
      (listAppend' (const _) (finish_pt _ _ _ _))))

end ExpLUTSaved.Uniform.Param
