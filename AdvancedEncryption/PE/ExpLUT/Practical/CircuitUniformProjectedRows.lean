import PE.ExpLUT.Practical.CircuitUniformProjectedTest
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors}
open Batch.Rows (Elem ext pos size loc ext_pick pos_1 pos_pick ext_best)
open Batch (Flags Tests schedule schedule_run best best_block slice_block)
open Cslib.Probability
variable (a : Extension.Profile) (z : BlockSampler.Initialized J.profile f)

theorem rows_at (P : Profile p) (D : BlockSampler.Tables p) (r : ℕ) (F : Pair p)
    (K : PK p) (T : Trap p) (v : Key p) (a : Extension.Profile) (w : List Bool) :
    let _ : NeZero p.q := ⟨h.hq.ne'⟩
    (attempts h P D r F K T v).read (Extension.indexed a (Extension.encode p) (Extension.slots p)
      (ColumnRetry.region p r) 4 w).2 =
    gather (fun i : Fin p.W => Extension.first r fun t =>
      ColumnRetry.check ((FiniteSampler.column (target K T F v i) P D).read
        (List.ofFn (Extension.slice w (ColumnRetry.start p r i t) (columnBits p))))) := by
  let _ : NeZero p.q := ⟨h.hq.ne'⟩
  dsimp only [attempts, FiniteSampler.Draw.rows, Extension.indexed]
  apply congrArg gather
  funext i
  simp only [ColumnRetry.read, BitString.ofList_ofFn, Extension.layer]
  apply congrArg (Extension.first r)
  funext t
  apply congrArg ColumnRetry.check
  apply congrArg (FiniteSampler.column _ _ _).read
  apply congrArg (@List.ofFn Bool (columnBits p))
  funext j
  have hb := ColumnRetry.start_end r i t
  have h : j.val + columnBits p * t.val + (r * columnBits p) * i.val < ColumnRetry.region p r := by
    rw [ColumnRetry.start, add_assoc, Nat.add_le_add_iff_left] at hb
    rw [show j.val + columnBits p * t.val + r * columnBits p * i.val =
      (i.val*r+t.val)*columnBits p + j.val by ring]
    exact (Nat.add_lt_add_left j.isLt _).trans_le hb
  change (List.ofFn (Extension.slice w (Extension.slots p*Extension.width) (ColumnRetry.region p r))).getD
    (j.val + columnBits p * t.val + (r * columnBits p) * i.val) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h]
  simp only [Option.getD_some, Extension.slice, ColumnRetry.start]
  apply congrArg (fun idx => w.getD idx false)
  ring

noncomputable def readAll (r : ℕ) (w : List Bool) (t : Fields p) (v : Elem p) :=
  gather (fun i : Fin p.W => Extension.first r fun j =>
    one h z t v i (Extension.slice w (ColumnRetry.start p r i.val j.val) (columnBits p)))

theorem probe_ok {x w : List Bool} {t : Fields p} {v : Elem p} {r : ℕ}
    (hx : (input h).get x = some t) (hv : ext p a (r+1) w = some v)
    (i : Fin p.W) (j : ℕ) (b : Fin (columnBits p)) :
    flags h a z x (List.ofFn (Batch.pick w (loc p r j))) (pos i b) =
      (one h z t v i (Batch.block (pos i) (Batch.pick w (loc p r j)))).isSome := by
  have e : ext p a 1 (List.ofFn (Batch.pick w (loc p r j))) = some v := (ext_pick w a r j).trans hv
  rw [flags_pos,probe,hx,Option.bind_some,e,Option.bind_some,
    slice_block (pos i) (pos_1 i)]

theorem read_selected {x w : List Bool} {t : Fields p} {v : Elem p} {r : ℕ}
    (hx : (input h).get x = some t) (hv : ext p a (r+1) w = some v) :
    readAll h z 1 (List.ofFn (best (flags h a z) x w (loc p r) r)) t v =
    readAll h z (r+1) w t v := by
  apply congrArg gather
  funext i
  rw [Batch.Indexed.first_one,Fin.val_zero,slice_block (pos i) (pos_1 i)]
  have u := best_block (pos i) (one h z t v i) (probe_ok h a z hx hv i) r
  simp only [pos_pick] at u
  exact u

noncomputable def result (r : ℕ) (x w : List Bool) :=
  (keyCode h).put (((input h).get x).bind fun t => (ext p a r w).bind fun v =>
    (readAll h z r w t v).bind (checkedKey (Extension.inflate p v)))

theorem eval_eq (r : ℕ) (x w : List Bool) :
    (stage h (ColumnRetry.allocation p r) (retryRun h J.profile (generated J.profile f z) a r)).eval x w =
      result h a z r x w := by
  apply congrArg (keyCode h).put
  apply congrArg (Option.bind ((input h).get x))
  funext t
  apply congrArg (Option.bind (ext p a r w))
  funext v
  exact congrArg (fun cols => Option.bind cols (checkedKey (Extension.inflate p v)))
    (rows_at h J.profile (generated J.profile f z) r (projection t.2) t.1.1 t.1.2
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

end EndKey
end ExpLUTSaved.Uniform.Depth
