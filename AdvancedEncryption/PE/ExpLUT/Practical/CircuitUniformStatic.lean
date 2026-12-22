import PE.ExpLUT.Practical.CircuitUniformPrograms

/-! Static programs use the same book format. The copy commands and the
end-of-input check are generated from the two dimensions. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

open Macro

def once (m n : ℕ) (k : Kernel) : Book :=
  ((m,0,n),pre (shiftA m 0) n,[],finish (shiftA 0 0) k)

theorem move_zero (k : Kernel) : k.move 0 = k := by
  have a : Bin.move 0 = id := by funext i; simp [Bin.move]
  have b : Ref.move 0 = id := by funext i; simp [Ref.move]
  simp [Kernel.move,a,b]

theorem once_compiled (m n : ℕ) (k : Kernel) (r : ℕ) :
    gen (once m n k) r = k.packet m n := by
  have h : unfoldBook (once m n k) r = k.stream m n := by
    unfold unfoldBook once
    dsimp only
    rw [render_pre,render_finish]
    simp [render,move_zero,Kernel.stream]
  rw [gen,h]
  simp [Kernel.packet,Kernel.fileSize,once]

abbrev Call := Book × ℕ

def codeword (x : Call) := gen x.1 x.2

def Computes (x : Call) (s : Stage) : Prop :=
  ∀ a w, w.length = s.coinCount →
    eval a (Assembler.decode (codeword x)).gates w = s.eval a w

def single (x : Image) : Call := (once x.coins x.inputs (Kernel.of x.file),0)

open ExpLUTSaved.EncNet (Frame startStore readAll copy loaded)

theorem same_start {m n r s : ℕ} (l : m+n ≤ r) (e : m+n ≤ s) (t : Frame m n) :
    startStore l t = startStore e t := by
  have h (i : ℕ) (a : m+i ≤ r) (b : m+i ≤ s) :
      loaded a t.2.val t.1.val = loaded b t.2.val t.1.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      specialize ih (by omega) (by omega)
      unfold loaded at *
      rw [copy.eq_2 m r,copy.eq_2 m s,List.foldl_append,List.foldl_append,ih]
      rfl
  specialize h n l e
  unfold loaded at h
  rw [startStore,startStore,readAll,readAll,List.foldl_append,List.foldl_append,h]
  rfl

theorem single_ok {s : Stage} {x : Image} (v : x.Realizes s) : Computes (single x) s := by
  obtain ⟨u,b,rfl,v⟩ := v
  unfold Computes single codeword
  dsimp only [Image.build]
  rw [once_compiled]
  intro a w e
  let t : Frame s.coinCount s.inputBound := (⟨w,e⟩,⟨a⟩)
  refine (packet_eval (Kernel.of b) t).trans ?_
  have h := v.evaluates t.2.val t.1.val e
  rw [expand,eval,List.foldl_append,kernel_exact] at h
  have l : s.coinCount+s.inputBound ≤ width s.coinCount s.inputBound u := by unfold width; omega
  change (startStore l t).out ++ (Kernel.of b).run (view (startStore l t)) = _ at h
  rw [(EncNet.start_spec l).2,List.nil_append] at h
  rw [same_start _ l]
  exact h

variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

def classic (g : BlockSampler.Factors) : Call :=
  let q := KeyNet.widths h z
  single (Image.build (KeyNet.classicalFile h z g q.1 q.2))

theorem classic_ok (g : BlockSampler.Factors) : Computes (classic h z g)
    (FinitePE.core h J.profile g (generated J.profile f z)).keyGen := by
  let q := KeyNet.widths h z
  exact single_ok (KeyNet.classical_valid h z g q.1 q.2).realizes

def indexedCall (r : ℕ) : Call := (Indexed.program h a z,r)

theorem indexed_ok (r : ℕ) : Computes (indexedCall h a z r)
    (Extension.indexedCore h J.profile (generated J.profile f z) a r).keyGen := by
  unfold Computes codeword indexedCall
  dsimp only
  rw [Indexed.compiled]
  exact (Indexed.correct h a z r).packet

def emptyBook := once (ColumnRetry.allocation p 0) (input h).bits (Rows.tail h a z 0)

def rowsCall (r : ℕ) : Call :=
  if r = 0 then (emptyBook h a z,0) else (Rows.program h a z,r-1)

theorem rows_ok (r : ℕ) : Computes (rowsCall h a z r)
    (ColumnRetry.core h J.profile (generated J.profile f z) r a).keyGen := by
  unfold Computes codeword rowsCall
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    dsimp only [emptyBook]
    rw [once_compiled]
    exact (Rows.tail_correct h a z 0).packet
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    dsimp only
    rw [Rows.compiled]
    exact (Rows.correct h a z (r+1)).packet

end ExpLUTSaved.Uniform.Batch
