import PE.ExpLUT.Practical.CircuitUniformBookCompiler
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
abbrev Probe := List Bin × List Ref
abbrev encProbe := encPair encOps encRefs

def probe {m n : ℕ} (p : Test m n) : Probe := (p.ops,List.ofFn p.bits)

def choose (m : ℕ) (x : Ref) (i : ℕ) : List Bin :=
  [whenTrue (x.move (base m)) (base m+i) m,
   whenFalse (x.move (base m)) i (m+1),
   ⟨m,m+1,Recipe.table (· || ·),i⟩]

def attempts (m n : ℕ) (bs : List Bool) (q : Probe) :=
  (Param.load (m+n+1) bs ++ q.1).map (Bin.move (base m)) ++
    q.2.zipIdx.flatMap fun x => choose m x.1 x.2

theorem attempts_eq {m n : ℕ} (p : Test m n) (bs : List Bool) :
    attempts m n bs (probe p) = (Param.setTest bs p).loop := by
  have e : (List.ofFn p.bits).zipIdx = (List.finRange m).map (fun i => (p.bits i,i.val)) := by
    apply List.ext_getElem
    · simp
    intro i h l
    simp [List.getElem_zipIdx]
  simp only [attempts,probe,e,List.flatMap_map]
  rfl

variable {bs : A → List Bool} {p : A → Probe}
theorem choose_pt {x : A → Ref} (h : Num E m)
    (u : ComputableTidilyInPolyTime x E encRef) (q : Num E i) :
    ComputableTidilyInPolyTime (fun t => choose (m t) (x t) (i t)) E encOps := by
  have l := unary_add.comp (prod h (const 2))
  have a := unary_add.comp (prod l (Ref_addr.comp u))
  have w := unary_add.comp (prod h (const 1))
  have y : ComputableTidilyInPolyTime (fun r : Option Bool => Recipe.table fun a b => r.getD a && b)
      encLiteral encTruth := of_finite _
  have v : ComputableTidilyInPolyTime (fun r : Option Bool => Recipe.table fun a b => !r.getD a && b)
      encLiteral encTruth := of_finite _
  have yy := y.comp (Ref_lit.comp u)
  have vv := v.comp (Ref_lit.comp u)
  exact cons' (makeBin a (unary_add.comp (prod l q)) yy h)
    (cons' (makeBin a q vv w) (cons' (makeBin h w (const _) q) (const [])))

theorem attempts_pt (h : Num E m) (w : Num E n)
    (u : ComputableTidilyInPolyTime bs E encBits)
    (q : ComputableTidilyInPolyTime p E encProbe) :
    ComputableTidilyInPolyTime (fun t => attempts (m t) (n t) (bs t) (p t)) E encOps := by
  have l := public_pt (unary_add.comp (prod (unary_add.comp (prod h w)) (const 1))) u
  apply listAppend' (relocate (unary_add.comp (prod h (const 2))) (listAppend' l q.fst'))
  apply flatMapWithInput (f := fun t x => choose (m t) x.1 x.2)
    ((ComputableInPolyTime.zipIdx encRef).tidy.comp q.snd')
  exact choose_pt (h.comp (fst _ _)) ((snd _ _).fst') ((snd _ _).snd')

end ExpLUTSaved.Uniform.Portable
