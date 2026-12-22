import PE.ExpLUT.Practical.CircuitUniformCompareTime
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

namespace Scan
variable (p : Scan)

theorem work_pt (a : Num E d) (b : Num E e) : Num E (fun x => p.work (d x) (e x)) := by
  unfold Num at *
  unfold work loc check size
  fun_prop

theorem loc_pt (a : Num E d) (b : Num E e) : Num E (fun x => p.loc (d x) (e x)) := by
  unfold Num at *
  unfold loc check size
  fun_prop

theorem args_pt (a : Num E d) (b : Num E e) (c : Num E l) :
    Copies E (fun x => p.args (d x) (e x) (l x)) := by
  have u : ComputableTidilyInPolyTime (fun x => decide (l x = 0)) E encBool :=
    decide_eq' c (const 0)
  have v := unary_sub.comp (prod (p.work_pt a b) (const 1))
  have y := unary_add.comp (prod (p.loc_pt a b) (const 1))
  have f : Num E (fun x => d x+p.left (e x) (l x)) := by
    unfold Num at *
    unfold left
    fun_prop
  have g : Num E (fun x => d x+p.right (e x) (l x)) := by
    unfold Num at *
    unfold right
    fun_prop
  exact (Copies.region a p.fixed).cat ((Copies.val u).cat ((Copies.one v none).cat
    (((Copies.region f p.col).cat (Copies.region g p.row)).cat (Copies.region y p.q))))

theorem layer_pt (a : Num E d) (b : Num E e) (c : Num E l) :
    Emits E (fun x => p.layer (d x) (e x) (l x)) := by
  have x := unary_add.comp (prod a (const p.fixed))
  have w := p.work_pt a b
  have z := unary_sub.comp (prod w (const 1))
  have ms := msb_pt (unary_add.comp (prod b (const 1))) (unary_add.comp (prod c (const 1)))
  exact (Emits.matches x z ms).cat
    (Emits.invokeAt (p.loc_pt a b) w (p.args_pt a b c) p.kernel)

theorem init_pt (a : Num E d) (b : Num E e) : Emits E (fun x => p.init (d x) (e x)) := by
  have v : Num E (fun x => p.check (d x) (e x)) := by
    unfold Num at *
    unfold check size
    fun_prop
  have w := p.loc_pt a b
  exact (Emits.one v v (Recipe.table fun i _ => i) w).cat
    (Emits.loadBits (unary_add.comp (prod w (const 1))) p.seed)

theorem before_pt (a : Num E d) (b : Num E e) : Emits E (fun x => p.before (d x) (e x)) := by
  have v := p.loc_pt a b
  have u := unary_add.comp (prod v (const 1))
  have f := unary_add.comp (prod a (const p.fixed))
  have w := unary_add.comp (prod a (const p.packed))
  have e' : Emits E (fun x => (List.range (e x)).flatMap (p.layer (d x) (e x))) := by
    apply Emits.forAll b
    unfold Num at *
    exact p.layer_pt (a.comp (by fun_prop)) (b.comp (by fun_prop)) (by unfold Num; fun_prop)
  exact ((p.init_pt a b).cat e').cat (((Copies.region u p.q).move f).cat
    (Emits.one v u (Recipe.table fun x y => x && !y) w))

end Scan
end ExpLUTSaved.Uniform.Depth
