import PE.ExpLUT.Practical.CircuitUniformProjection
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

variable {K : S → PK p} {C : S → CT p} {w : S → Row p} {v : S → Box p}
  {b a d : S → Bool}

def chooseCost (p : Params) := storeCost p (muxP p) (muxP p)
def nextFee (p : Params) :=
  storeCost p 0 0+(chooseCost p+(advanceFee p+chooseCost p))

def nextBox (K : PK p) (C : CT p) (w : Row p) (first active later : Bool) (v : Box p) :=
  let prev := expandBox v
  let cur := if first then start K C else prev
  pack (if active then advance K C w later cur else prev)

include h
def chooseBox {A B : S → Pair p} (k : Known G b) (x : Stored p G A) (y : Stored p G B) :
    Calc G (chooseCost p) (Stored p) (fun t => if b t then A t else B t) := by
  apply materialize
  · intro r j L l
    simpa only [ite_apply,apply_ite Prod.fst] using
      pMux h (k.inc l) (sv _ sz l (x.1 r j)) (sv _ sz l (y.1 r j))
  · intro j L l
    simpa only [ite_apply,apply_ite Prod.snd] using
      pMux h (k.inc l) (sv _ sz l (x.2 j)) (sv _ sz l (y.2 j))

def nextNet (k : PublicW p G K) (c : CipherW p G C) (f : RowW p G w)
    (first : Known G b) (active : Known G a) (later : Known G d) (x : BoxW p G v) :
    Calc G (nextFee p) (BoxW p) (fun t =>
      nextBox (K t) (C t) (w t) (b t) (a t) (d t) (v t)) := by
  have z := restoreBox x
  apply (initNet k c).thenDo
  intro D i y
  obtain ⟨E,l,u⟩ := chooseBox h (first.inc i) y (stableStored i z) D (Sub.refl _)
  have e := i.trans l.sub
  obtain ⟨M,r,g⟩ := advanceNet h ((publicParser h).stable e k) ((cipherParser h).stable e c)
    ((rowParser h).stable e f) (later.inc e) u E (Sub.refl _)
  have j := e.trans r.sub
  obtain ⟨_,s,w⟩ := chooseBox h (active.inc j) g (stableStored j z) M (Sub.refl _)
  exact ⟨_,l.seq (r.seq s),w⟩

omit h in
theorem next_eq (K : PK p) (C : CT p) (w : Row p) (later : Bool) (A : Pair p) :
    nextBox K C w false true later (pack A) = pack (advance K C w later A) :=
  ((same_pack A).advanceEq K C w later).pack_eq

end ExpLUTSaved.Uniform.Depth
