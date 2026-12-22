import PE.ExpLUT.Practical.CircuitUniformPublicWrites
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
variable {a b c d e l i j m n r u v : A → ℕ}

open Depth (Num Emits Copies Scan msb_pt reader_pt)
variable {p : A → Scan} (hp : ComputableTidilyInPolyTime p E encScan)
include hp

@[fun_prop] theorem q_pt : Num E (fun t => (p t).q) := length_bits_comp (Scan_seed.comp hp)
@[fun_prop] theorem packed_pt : Num E (fun t => (p t).packed) :=
  unary_add.comp (prod (Scan_fixed.comp hp) (q_pt hp))

theorem work_pt (a : Num E d) (b : Num E e) : Num E (fun x => (p x).work (d x) (e x)) := by
  unfold Num at *
  unfold Scan.work Scan.loc Scan.check Scan.size
  fun_prop

theorem loc_pt (a : Num E d) (b : Num E e) : Num E (fun x => (p x).loc (d x) (e x)) := by
  unfold Num at *
  unfold Scan.loc Scan.check Scan.size
  fun_prop

theorem args_pt (a : Num E d) (b : Num E e) (c : Num E l) :
    Copies E (fun x => (p x).args (d x) (e x) (l x)) := by
  have u : ComputableTidilyInPolyTime (fun x => decide (l x = 0)) E encBool :=
    decide_eq' c (const 0)
  have v := unary_sub.comp (prod (work_pt hp a b) (const 1))
  have y := unary_add.comp (prod (loc_pt hp a b) (const 1))
  have f : Num E (fun x => d x+(p x).left (e x) (l x)) := by
    unfold Num at *
    unfold Scan.left
    fun_prop
  have g : Num E (fun x => d x+(p x).right (e x) (l x)) := by
    unfold Num at *
    unfold Scan.right
    fun_prop
  exact (region a (Scan_fixed.comp hp)).cat ((Copies.val u).cat ((Copies.one v none).cat
    (((region f (Scan_col.comp hp)).cat (region g (Scan_row.comp hp))).cat (region y (q_pt hp)))))

theorem layer_pt (a : Num E d) (b : Num E e) (c : Num E l) :
    Emits E (fun x => (p x).layer (d x) (e x) (l x)) := by
  have x := unary_add.comp (prod a (Scan_fixed.comp hp))
  have w := work_pt hp a b
  have z := unary_sub.comp (prod w (const 1))
  have ms := msb_pt (unary_add.comp (prod b (const 1))) (unary_add.comp (prod c (const 1)))
  exact (Emits.matches x z ms).cat
    (invoke (loc_pt hp a b) w (args_pt hp a b c) (Scan_kernel.comp hp))

theorem init_pt (a : Num E d) (b : Num E e) : Emits E (fun x => (p x).init (d x) (e x)) := by
  have v : Num E (fun x => (p x).check (d x) (e x)) := by
    unfold Num at *
    unfold Scan.check Scan.size
    fun_prop
  have w := loc_pt hp a b
  exact (Emits.one v v (Recipe.table fun i _ => i) w).cat
    (emit (public_pt (unary_add.comp (prod w (const 1))) (Scan_seed.comp hp)))

theorem before_pt (a : Num E d) (b : Num E e) : Emits E (fun x => (p x).before (d x) (e x)) := by
  have v := loc_pt hp a b
  have u := unary_add.comp (prod v (const 1))
  have f := unary_add.comp (prod a (Scan_fixed.comp hp))
  have w := unary_add.comp (prod a (packed_pt hp))
  have e' : Emits E (fun x => (List.range (e x)).flatMap ((p x).layer (d x) (e x))) := by
    apply Emits.forAll b
    unfold Num at *
    exact layer_pt (hp.comp (fst _ _)) (a.comp (by fun_prop)) (b.comp (by fun_prop)) (by unfold Num; fun_prop)
  exact ((init_pt hp a b).cat e').cat (((region u (q_pt hp)).move f).cat
    (Emits.one v u (Recipe.table fun x y => x && !y) w))

theorem link_pt (u : Num E d) (v : Num E e) {c : A → Call}
    (a : ComputableTidilyInPolyTime c E encCall) :
    ComputableTidilyInPolyTime (fun x => (p x).link (d x) (e x) (c x)) E encBits := by
  have z := bitsDropWithInput (unfold_pt.comp a) (length_bits_comp (reader_pt u (packed_pt hp)))
  have n : Num E (fun x => (p x).size (e x)) := by
    unfold Num at *
    unfold Scan.size
    fun_prop
  have r := bitsAppend (reader_pt u n) (bitsAppend (show ComputableTidilyInPolyTime
    (fun x => ((p x).before (d x) (e x)).flatMap Bin.bits) E encBits from before_pt hp u v) z)
  have w := unary_add.comp (prod (unary_add.comp (prod u n)) (const 1))
  exact bitsAppend (bitsAppend (unary_pt.comp u)
    (unary_pt.comp (unary_add.comp (prod w (length_bits_comp r))))) r

end ExpLUTSaved.Uniform.Portable
