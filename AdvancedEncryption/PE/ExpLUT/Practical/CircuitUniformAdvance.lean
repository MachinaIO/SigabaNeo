import PE.ExpLUT.Practical.CircuitUniformBox
/-! A layer receives one public row, its position flags and two stored
matrix windows. The same code runs at every index. -/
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

def lookup (p : Params) (w : Row p) (later : Bool) (e : ℕ) : Mat p :=
  let v := ∑ u : Fin p.W, entry p e u (w.2 u) later
  fun r j => negacyclicMul v (gad p r j)

def mix (Y : Fin p.W → Pair p) (w : Row p) (later : Bool) : Pair p :=
  (fun r j => ∑ e, product p (Y e).1 (lookup p w later e) r j,
    fun j => ∑ e, product p (fun _ => (Y e).2) (lookup p w later e) 0 j)

def advance (K : PK p) (C : CT p) (w : Row p) (later : Bool) (A : Pair p) : Pair p :=
  mix (fun e => route K C (multiply K C w.1 A) e) w later

def tableFee (p : Params) := sumP p p.W (pickP p (p.w+1) (muxP p))+0+timesP p
def mixFee (p : Params) :=
  let u := sumP p p.W (productP p 0 (tableFee p))
  storeCost p u u
def advanceFee (p : Params) := readMix p+(p.W*(p.r*radixCost p)+mixFee p)

variable {d : S → Bool} {w : S → Row p} {K : S → PK p} {C : S → CT p} {A : S → Pair p}

include h
def termNet (b : Known G d) (e u z : ℕ) :
    PolyPlan G (muxP p) (fun t => entry p e u z (d t)) := by
  intro D g
  unfold entry
  exact pMux h (b.inc g)
    (a := fun _ => mono (group p e*(2*p.n-u)+z) (p.W : ZMod p.q)⁻¹)
    (b := fun _ => mono (group p e*(2*p.n-u)) ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹))
    (fun _ => zc _) (fun _ => zc _)

def lookupNet (v : RowW p G w) (b : Known G d) (e r j : ℕ) :
    PolyPlan G (tableFee p) (fun t => lookup p (w t) (d t) e r j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold lookup
  apply pMul h.qBits _ (constant _)
  apply pSum h
  intro u
  exact pick h (z := fun t => ((w t).2 u).castSucc)
    (a := fun t z => entry p e u z (d t)) (v.2 u) (fun z => termNet h b e u z)

def mixNet {Y : S → Fin p.W → Pair p} (v : RowW p G w) (b : Known G d)
    (y : Vec p.W (Stored p) G Y) :
    Calc G (mixFee p) (Stored p) (fun t => mix (Y t) (w t) (d t)) := by
  apply materialize
  · intro r j
    simp only [mix]
    apply pSum h
    intro e
    exact pProduct h (fun l => (y e).top r.isLt (col l))
      (fun l => lookupNet h v b e (l.val/p.tau) j)
  · intro j
    simp only [mix]
    apply pSum h
    intro e
    exact pProduct h (fun l => (y e).low (col l))
      (fun l => lookupNet h v b e (l.val/p.tau) j)

def advanceNet (k : PublicW p G K) (c : CipherW p G C) (v : RowW p G w) (b : Known G d)
    (x : Stored p G A) :
    Calc G (advanceFee p) (Stored p) (fun t => advance (K t) (C t) (w t) (d t) (A t)) := by
  apply (chooseMix h k c x (a := fun t => (w t).1.castSucc) v.1).thenDo
  intro D g a
  let Y := fun t (e : Fin p.W) => route (K t) (C t)
    (multiply (K t) (C t) (w t).1 (A t)) e
  obtain ⟨_,r,y⟩ := vector stableStored (x := Y) (u := p.r*radixCost p)
    (fun e => routeNet h ((publicParser h).stable g k) ((cipherParser h).stable g c) a e)
  obtain ⟨_,s,z⟩ := mixNet h ((rowParser h).stable (g.trans r.sub) v) (b.inc (g.trans r.sub)) y _ (Sub.refl _)
  exact ⟨_,r.seq s,z⟩

end ExpLUTSaved.Uniform.Depth
