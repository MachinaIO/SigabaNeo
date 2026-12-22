import PE.ExpLUT.Practical.CircuitUniformProbe

/-! Exact replay of the whole-column retry schedule, including a zero
attempt count. Positive counts use a reusable single-attempt plan. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)
namespace Rows
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

noncomputable def readAll (r : ℕ) (w : List Bool) (t : Fields p) (v : Elem p) :=
  gather (fun i : Fin p.W => Extension.first r fun j =>
    one h z t v i (Extension.slice w (ColumnRetry.start p r i.val j.val) (columnBits p)))

theorem probe_ok {x w : List Bool} {t : Fields p} {v : Elem p} {r : ℕ}
    (hx : (input h).get x = some t) (hv : ext p a (r+1) w = some v)
    (i : Fin p.W) (j : ℕ) (b : Fin (columnBits p)) :
    flags h a z x (List.ofFn (pick w (loc p r j))) (pos i b) =
      (one h z t v i (block (pos i) (pick w (loc p r j)))).isSome := by
  have e : ext p a 1 (List.ofFn (pick w (loc p r j))) = some v := (ext_pick w a r j).trans hv
  rw [flags_pos,probe,hx,Option.bind_some,e,Option.bind_some,
    slice_block (pos i) (pos_1 i)]

theorem read_selected {x w : List Bool} {t : Fields p} {v : Elem p} {r : ℕ}
    (hx : (input h).get x = some t) (hv : ext p a (r+1) w = some v) :
    readAll h z 1 (List.ofFn (best (flags h a z) x w (loc p r) r)) t v =
    readAll h z (r+1) w t v := by
  apply congrArg gather
  funext i
  rw [Indexed.first_one,Fin.val_zero,slice_block (pos i) (pos_1 i)]
  have u := best_block (pos i) (one h z t v i) (probe_ok h a z hx hv i) r
  simp only [pos_pick] at u
  exact u

noncomputable def result (r : ℕ) (x w : List Bool) :=
  (keyCode h).put (((input h).get x).bind fun t => (ext p a r w).bind fun v =>
    (readAll h z r w t v).bind (checkedKey (Extension.inflate p v)))

theorem eval_eq (r : ℕ) (x w : List Bool) :
    (ColumnRetry.core h J.profile (generated J.profile f z) r a).keyGen.eval x w =
      result h a z r x w := by
  apply congrArg (keyCode h).put
  apply congrArg (Option.bind ((input h).get x))
  funext t
  apply congrArg (Option.bind (ext p a r w))
  funext v
  exact congrArg (fun cols => Option.bind cols (checkedKey (Extension.inflate p v)))
    (ColumnRetry.rows_at h J.profile (generated J.profile f z) r t.2 t.1.1 t.1.2
      (Extension.inflate p v) a w)

private theorem bindAux {A B : Type} {x : Option A} {f g : A → Option B}
    (h : ∀ i, x = some i → f i = g i) : x.bind f = x.bind g := by
  cases x with
  | none => rfl
  | some i => exact h i rfl

theorem result_eq (r : ℕ) (x w : List Bool) :
    result h a z 1 x (List.ofFn (best (flags h a z) x w (loc p r) r)) =
    result h a z (r+1) x w := by
  have k : ext p a 1 (List.ofFn (best (flags h a z) x w (loc p r) r)) =
      ext p a (r+1) w := ext_best _ _ _ _ _
  rw [result,result,k]
  apply congrArg (keyCode h).put
  apply bindAux
  intro t hx
  apply bindAux
  intro v hv
  exact congrArg (fun cols => Option.bind cols (checkedKey (Extension.inflate p v)))
    (read_selected h a z hx hv)

def tail (r : ℕ) : Kernel :=
  let v := KeyNet.widths h z
  Kernel.of (KeyNet.Indexed.retryFile h v.1 v.2 z a r)

theorem tail_correct (r : ℕ) : Correct (tail h a z r)
    (ColumnRetry.core h J.profile (generated J.profile f z) r a).keyGen := by
  let v := KeyNet.widths h z
  exact end_correct (S := (ColumnRetry.core h J.profile (generated J.profile f z) r a).keyGen)
    (KeyNet.build h (KeyNet.Indexed.retryBody h v.1 v.2 z a r)) (fun _ => rfl)

def tester : Test (size p) (input h).bits :=
  let p' := probes h a z
  let r := width (size p) (input h).bits (budget h a J.data.precision)
  ⟨code r p'.2.1,fun i => Ref.of ((p'.2.2 i).src.decode r)⟩

theorem tests : Tests (tester h a z) (flags h a z) := (probes h a z).tests

def kernel : ℕ → Kernel
  | 0 => tail h a z 0
  | r+1 => schedule (ColumnRetry.allocation p (r+1)) r (tester h a z) (tail h a z 1) (loc p r)

theorem correct (r : ℕ) : Correct (kernel h a z r)
    (ColumnRetry.core h J.profile (generated J.profile f z) r a).keyGen := by
  cases r with
  | zero => exact tail_correct h a z 0
  | succ r =>
    constructor
    intro x w s hw e
    obtain ⟨t,l,b⟩ := schedule_run _ r (tester h a z) (tail h a z 1)
      (loc p r) (tests h a z) e (loc_lt r)
    refine b.trans (((tail_correct h a z 1).run _ _ _ List.length_ofFn l).trans ?_)
    exact (eval_eq h a z 1 x _).trans
      ((result_eq h a z r x w).trans (eval_eq h a z (r+1) x w).symm)

end Rows
end ExpLUTSaved.Uniform.Batch
