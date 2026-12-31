import SigabaNeoStd.Lattices.GPU.Circuit.Vector

/-! # Coin-buffer subcircuits

The tape has exactly eight bits per ABI byte. No resampling or conditioning is
permitted, even when the program reports failure.
-/
namespace SigabaNeo.Lattices.GPU

open Fixed Hardware Hardware.PTX PtxSym
open Fixed.Unsigned (Word Context Title)

abbrev DrawNet (c : ℕ) (w : Width) :=
  {C : Context} → Word C (8*c) → Word C w.n

variable {c n : ℕ} {w : Width}

def drawPort (hc : 0 < c) : Word (Unsigned.random (8*c-1+1)) (8*c) :=
  (Unsigned.coins _).cast (by omega)

def draw (title : Title) (hc : 0 < c) (w : Width) (g : DrawNet c w) :=
  Unsigned.draw title (8*c-1) w (g (drawPort hc))

/-- Input coins and output sizes are byte counts. -/
def drawCall (params : List UInt64) (n : ℕ) : Call 0 :=
  ⟨singleThreadPtxConfig, params, Fin.elim0, fun _ => n, 0⟩

def sampler (w : Width) (image : Artifact) (params : List UInt64) (n c : ℕ)
    (run : ByteArray → Env [.uint w]) (encode : Env [.uint w] → Reply 1)
    (faithful : Function.Injective encode) : Kernel 0 [] [.uint w] where
  image := image
  call _ := drawCall params n
  coinBytes := c
  run _ := run
  encode := encode
  faithful := faithful

/-- Match a finite word reader with the circuit on every input tape.
A compiled kernel certificate adds decoding and execution to this agreement. -/
theorem draw_agreement {hc : 0 < c} {title : Title} {g : DrawNet c w}
    {run : ByteArray → Env [.uint w]}
    (he : ∀ {C : Context} (u : Word C (8*c)) (x : C.Input),
      run (tapeBytes (u.bits x).toFin) = .cons ⟨(g u).bits x⟩ .nil) :
    Agreement (draw title hc w g) c (fun _ ↦ run) := by
  have h : (draw title hc w g).circuit.coins = 8*c :=
    (Unsigned.draw_coins title (out := w) (g (drawPort hc))).trans (by omega)
  refine ⟨h, ?_⟩
  intro x r
  let u := drawPort hc
  let y : (Unsigned.random (8*c-1+1)).Input := r.extractLsb' 0 (8*c-1+1)
  have hy : u.bits y = r.cast h := by
    unfold u drawPort
    rw [Word.bits_cast]
    change (r.extractLsb' 0 (8*c-1+1)).cast _ = _
    rw [BitVec.extractLsb'_eq_cast (by omega), BitVec.cast_cast]
  have hx := he u y
  rw [hy] at hx
  exact hx

theorem sampler_correct {hc : 0 < c} {title : Title} {g : DrawNet c w} {art : Artifact}
    {prog : PtxProgram} {params : List UInt64} {run : ByteArray → Env [.uint w]}
    {encode : Env [.uint w] → Reply 1} {faithful : Function.Injective encode}
    (hd : decodePtx art = some prog)
    (hfit : n + params.length*8 + c + (68*1024*1024+24) < 2^47)
    (hr : ∀ b : ByteArray, b.size = c →
      ptxSemantics.Terminates prog (some singleThreadPtxConfig) params 0 1 Fin.elim0 Fin.elim0
        b (fun _ => n) (fun _ => 8) 0 [] (encode (run b)).status (encode (run b)).views)
    (he : ∀ {C : Context} (u : Word C (8*c)) (x : C.Input),
      run (tapeBytes (u.bits x).toFin) = .cons ⟨(g u).bits x⟩ .nil) :
    (sampler w art params n c run encode faithful).Correct (draw title hc w g) := by
  refine ⟨⟨prog, hd, fun _ => ⟨?_, ?_⟩⟩, draw_agreement he⟩
  · change (drawCall params n).Fits c
    simp [Call.Fits, drawCall]
    omega
  · intro b hb
    have h0 : (Fin.elim0 : Fin 0 → ℕ) = fun _ => 8 := funext fun i => Fin.elim0 i
    have ht := hr b hb
    rw [h0] at ht
    exact ht

def wordSampler (hn : 0 < n) (art : Artifact) (params : List UInt64) (c : ℕ)
    (f : ByteArray → Words) :=
  sampler (wordsWidth n hn) art params (8*n) c (fun b => output hn (f b)) (encodeOutput hn)
    (encodeOutput_injective hn)

theorem wordSampler_correct {hn : 0 < n} {hc : 0 < c} {title : Title} {art : Artifact}
    {prog : PtxProgram} {params : List UInt64} {f : ByteArray → Words}
    {g : {C : Context} → Word C (8*c) → Wires C}
    (hd : decodePtx art = some prog)
    (hfit : 8*n + params.length*8 + c + (68*1024*1024+24) < 2^47)
    (hr : ∀ b : ByteArray, b.size = c →
      ptxSemantics.Terminates prog (some singleThreadPtxConfig) params 0 1 Fin.elim0 Fin.elim0
        b (fun _ => 8*n) (fun _ => 8) 0 [] 0 (fun _ => ofWords n (f b)))
    (he : ∀ {C : Context} (u : Word C (8*c)) (x : C.Input) (i : ℕ), i < n →
      (g u i).value x = f (tapeBytes (u.bits x).toFin) i) :
    (wordSampler hn art params c f).Correct
      (draw title hc (wordsWidth n hn) (fun u => Word.collect (g u) n)) := by
  unfold wordSampler
  refine sampler_correct hd hfit (fun b hb => ?_) ?_
  · rw [encodeOutput_output]
    exact hr b hb
  · intro C u x
    have h : packWords n (f (tapeBytes (u.bits x).toFin)) = (Word.collect (g u) n).bits x :=
      packWords_eq_collect fun i hi => (he u x i hi).symm
    exact congrArg (fun z => Bundle.cons (Val.mk (t := port n hn) z) .nil) h

end SigabaNeo.Lattices.GPU
