import SigabaNeoStd.GPU.PTX.Block.Maximum

/-!
# Lane segments between atomic maxima

The private payload has a source and a destination image. The common
word is tracked separately. Each continuation has to handle every possible
old word even when the code subsequently discards the register.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {s z : Thread} {w : Word}
  {R W U V : Loc → Prop} {M N : Mem} {a b i k v cap : ℕ} {H J : Thread → Prop}

/-- A successful path to a local postcondition with private writes and
maximum contribution `v` to the shared word. -/
inductive Path (P : Machine T) (t : T) (w : Word) (R : Loc → Prop) (M N : Mem)
    (H : Thread → Prop) : Thread → (Loc → Prop) → ℕ → Prop
  | done {s : Thread} (finish : H s) : Path P t w R M N H s blank 0
  | segment {s z : Thread} {U W : Loc → Prop} {v : ℕ}
      (lane : Lane P t R M N s z U) (rest : Path P t w R M N H z W v) :
      Path P t w R M N H s (fun l => U l ∨ W l) v
  | update {s : Thread} {dest : Reg} {ptr src : Src Reg} {sp : Win} {i a v : ℕ} {W : Loc → Prop}
      (ok : s.fault = false)
      (pc : (P.env t).code[s.pc]? = some (none,w.instr dest ptr src sp))
      (hp : s.val (P.env t) ptr = some i) (hs : s.val (P.env t) src = some a)
      (hv : a < 2^(8*w.n))
      (addr : (P.env t).bytes sp w.n w.n i = some w.locs)
      (rest : ∀ old : Fin (2^(8*w.n)), Path P t w R M N H (s.set dest old.val).adv W v) :
      Path P t w R M N H s W (max a v)

theorem Path.plain (lane : Lane P t R M N s z U) (finish : H z) :
    Path P t w R M N H s U 0 := by
  simpa only [blank,or_false] using Path.segment (w := w) lane (.done finish)

theorem Path.before (lane : Lane P t R M N s z blank) (rest : Path P t w R M N H z W v) :
    Path P t w R M N H s W v := by
  simpa only [blank,false_or] using Path.segment lane rest

theorem Path.bind (h : Path P t w R M N H s U a)
    (rest : ∀ z, H z → Path P t w R M N J z W b) :
    Path P t w R M N J s (fun l => U l ∨ W l) (max a b) := by
  induction h with
  | done finish => simpa only [blank,false_or,Nat.zero_max] using rest _ finish
  | segment lane _ ih =>
    simpa only [or_assoc] using Path.segment lane ih
  | update ok pc hp hs hv addr _ ih =>
    rw [max_assoc]
    exact .update ok pc hp hs hv addr ih

theorem Path.thenDo (h : Path P t w R M N H s blank a)
    (rest : ∀ z, H z → Path P t w R M N J z W b) :
    Path P t w R M N J s W (max a b) := by
  simpa only [blank,false_or] using h.bind rest

theorem Path.map (h : Path P t w R M N H s W v) (f : ∀ z, H z → J z) :
    Path P t w R M N J s W v := by
  simpa only [blank,or_false,Nat.max_zero] using
    h.bind (W := blank) (b := 0) (J := J) fun z hz => .done (f z hz)

end PtxSym.Block.Maximum
