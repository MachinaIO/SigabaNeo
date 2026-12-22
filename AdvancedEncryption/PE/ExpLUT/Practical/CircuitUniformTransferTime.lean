import PE.ExpLUT.Practical.CircuitUniformInstructionTime
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
variable {α β : Type} {E : α ↪ List Bool} {D : β ↪ List Bool}
variable {f g : α → List Bin} {d e l : α → ℕ}

variable {x y : α → List Ref}

structure Copies (E : α ↪ List Bool) (x : α → List Ref) : Prop where
  len : Num E (fun i => (x i).length)
  move : ∀ {j}, Num E j → Emits E (fun i => copy (j i) (x i))

theorem Copies.cat (p : Copies E x) (q : Copies E y) : Copies E (fun i => x i ++ y i) := by
  constructor
  · simp only [List.length_append]
    exact unary_add.comp (prod p.len q.len)
  · intro j h
    simp only [copy,List.zipIdx_append,List.map_append]
    exact (p.move h).cat (q.move (unary_add.comp (prod h p.len)))

theorem Copies.one (p : Num E d) (b : Option Bool) :
    Copies E (fun i => [⟨d i,b⟩]) := by
  exact ⟨const 1,fun h => Emits.one p p (Recipe.table (fun a _ => b.getD a)) h⟩

theorem Copies.val {b : α → Bool} (p : ComputableTidilyInPolyTime b E encBool) :
    Copies E (fun i => [lit (b i)]) := by
  refine ⟨const 1,?_⟩
  intro j h
  have e : (fun i => copy (j i) [lit (b i)]) = fun i =>
      if b i then copy (j i) [lit true] else copy (j i) [lit false] := by
    funext i; cases b i <;> rfl
  rw [e]
  exact Emits.alt p ((Copies.one (const 0) (some true)).move h)
    ((Copies.one (const 0) (some false)).move h)

theorem Copies.shifted (p : Num E d) (l : List Ref) :
    Copies E (fun i => l.map (Ref.move (d i))) := by
  induction l with
  | nil => exact ⟨const 0,fun _ => const []⟩
  | cons a l ih => exact (Copies.one (unary_add.comp (prod p (const a.addr))) a.lit).cat ih

theorem Copies.region (p : Num E d) (n : ℕ) : Copies E (fun i => refs (d i) n) := by
  simpa only [refs,List.map_map,wire,Ref.move,Function.comp_def] using
    Copies.shifted p ((List.range n).map wire)

theorem Emits.loadBits (p : Num E d) (l : List Bool) :
    Emits E (fun i => Param.load (d i) l) := by
  induction l generalizing d with
  | nil => exact const []
  | cons b bs ih =>
    simp only [Param.load,List.zipIdx_cons,List.map_cons]
    exact (Emits.one (const 0) (const 0) (Recipe.table fun _ _ => b) p).cat
      (ih (unary_add.comp (prod p (const 1))))

theorem Emits.invokeAt (p : Num E d) (q : Num E e) (w : Copies E x) (k : Kernel) :
    Emits E (fun i => invoke (d i) (e i) (x i) k) :=
  (((w.cat (Copies.val (const true))).move q).cat (Emits.moves q k.ops)).cat
    ((Emits.one p (unary_add.comp (prod q (const k.flag.addr)))
      (Recipe.table fun a b => a && k.flag.lit.getD b) p).cat
      ((Copies.shifted q k.out).move (unary_add.comp (prod p (const 1)))))

end ExpLUTSaved.Uniform.Depth
