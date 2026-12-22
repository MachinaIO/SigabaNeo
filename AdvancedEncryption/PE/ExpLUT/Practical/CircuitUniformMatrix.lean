import PE.ExpLUT.Practical.CircuitUniformProgram

/-! Materialize a finite window of each intermediate matrix, including
all columns addressed by decomposition and by the final extended key. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

def rowsN (p : Params) := m p + 2
def cols (p : Params) := p.keyLength + m p + 1
def storeCost (p : Params) (u v : ℕ) := rowsN p * (cols p * u) + cols p * v

def Stored (p : Params) (G : Ctx S) (A : S → Pair p) :=
  Vec (rowsN p) (Vec (cols p) (Narrow p)) G
    (fun t r j => (A t).1 r.val j.val) ×'
  Vec (cols p) (Narrow p) G (fun t j => (A t).2 j.val)

def stableStored : Stable (S := S) (Stored p) :=
  fun _ _ e _ a => ⟨sv _ (sv _ (sv _ sz)) e a.1,sv _ (sv _ sz) e a.2⟩

variable {A : S → Pair p}
def materialize
    (a : ∀ (r : Fin (rowsN p)) (j : Fin (cols p)), PolyPlan G u (fun t => (A t).1 r j))
    (b : ∀ j : Fin (cols p), PolyPlan G v (fun t => (A t).2 j)) :
    Calc G (storeCost p u v) (Stored p) A := by
  have x : Calc G (rowsN p*(cols p*u)) (Vec (rowsN p) (Vec (cols p) (Narrow p)))
      (fun t r j => (A t).1 r j) :=
    Calc.vec (sv _ (sv _ sz)) fun r => Calc.vec (sv _ sz) (a r)
  have y : Calc G (cols p*v) (Vec (cols p) (Narrow p))
      (fun t j => (A t).2 j) := Calc.vec (sv _ sz) b
  exact x.both y (sv _ (sv _ (sv _ sz)))

def Stored.top (a : Stored p G A) {r j : ℕ} (hr : r < rowsN p) (hj : j < cols p) :
    PolyPlan G 0 (fun t => (A t).1 r j) := available (a.1 ⟨_,hr⟩ ⟨_,hj⟩)
def Stored.low (a : Stored p G A) {j : ℕ} (hj : j < cols p) :
    PolyPlan G 0 (fun t => (A t).2 j) := available (a.2 ⟨_,hj⟩)

def plusP (p : Params) := p.n * addCost (small p)
def timesP (p : Params) := p.n * convCost p.n (small p)
def decompP (p : Params) := p.n * digitCost (small p) (small p)
def sumP (p : Params) (n u : ℕ) := p.n * (n * (u+addCost (small p)))
def downP (p : Params) :=
  let k := large p
  p.n*((k+1)*5 + divCost (k+1) k + (k+1)*modStep (small p))
def dcP (p : Params) := 0+p.n*mulCost (large p)+downP p
def productP (p : Params) (u v : ℕ) := sumP p (m p) (u+(v+decompP p)+timesP p)
def muxP (p : Params) := p.n * choiceCost (small p)
def pickP (p : Params) (n u : ℕ) := u+n*(u+n*4+muxP p)

include h
def pSum {b : S → Fin n → R p}
    (a : ∀ i, PolyPlan G u (fun t => b t i)) :
    PolyPlan G (sumP p n u) (fun t => ∑ i, b t i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  intro D e
  apply vector sz
  intro j L l
  simp only [Finset.sum_apply]
  apply RingNet.sum h.qBits
  intro i M g
  obtain ⟨_,r,w⟩ := a i _ ((e.trans l).trans g)
  exact ⟨_,r,w j⟩

def pDown {a : S → Big p} (w : PolyPlan G u a) :
    PolyPlan G (u+downP p) (fun t => down p (a t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  have hp : 0 < p.p := Nat.pos_of_mul_pos_right h.hQ
  have le : p.p ≤ 2^large p := (Nat.le_mul_of_pos_right p.p h.hq).trans h.QBits
  have half : Net.Fits (fun _ : S => p.p/2) (large p) := fun _ => by dsimp; omega
  apply w.thenDo
  intro D _ y
  apply vector sz
  intro i L l
  have hadd := (zfit (fun t => a t i) h.QBits).add half
  obtain ⟨_,s,x⟩ := Net.add (sz l (y i)) (wc _) hadd
  obtain ⟨_,d,v⟩ := quotient p.p hp le x hadd
  obtain ⟨_,b,o⟩ := RingNet.cast h.qBits v (n := large p+1)
    (fun t => (Nat.div_le_self _ _).trans_lt (hadd t))
  exact ⟨_,(s.seq d).seq b,o⟩

def pDc {a : S → Big p} (w : PolyPlan G 0 a) (d : ℕ) :
    PolyPlan G (dcP p) (fun t => dc p (a t) d) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  unfold dc
  apply pDown h
  apply w.thenDo
  intro D _ y
  apply vector sz
  intro i L l
  exact times h.QBits (zc _) (sz l (y i))

def pDec {a : S → R p} (w : PolyPlan G u a) (d : ℕ) :
    PolyPlan G (u+decompP p) (fun t => Compact.dec p d (a t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply w.thenDo
  intro D _ y
  apply vector sz
  intro i L l
  exact digitNet h h.qBits (sv _ sz l y) d i

def pProduct {a b : S → Mat p} {r j : ℕ}
    (x : ∀ i : Fin (m p), PolyPlan G u (fun t => a t r i))
    (y : ∀ i : Fin (m p), PolyPlan G v (fun t => b t (i.val/p.tau) j)) :
    PolyPlan G (productP p u v) (fun t => product p (a t) (b t) r j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold product
  apply pSum h
  intro i
  exact pMul h.qBits (x i) (pDec h (y i) _)

def pMux {a b : S → R p} {c : Sig S} (x : Known G c)
    (y : Narrow p G a) (z : Narrow p G b) :
    Σ H, Plan G H (muxP p) ×' Narrow p H (fun t => if c t then a t else b t) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply vector sz
  intro i L e
  simp only [ite_apply]
  exact chooseZ h.qBits (x.inc e) (sz e (y i)) (sz e (z i))

def pick {a : S → ℕ → R p} {z : S → Fin n} (x : Index G z)
    (y : ∀ i, PolyPlan G u (fun t => a t i)) :
    PolyPlan G (pickP p n u) (fun t => a t (z t).val) := by
  intro D e
  have step (l : ℕ) (hl : l ≤ n) : Σ H, Plan D H (u+l*(u+n*4+muxP p)) ×'
      Narrow p H (fun t => a t (min (z t).val l)) := by
    induction l with
    | zero => simp only [min_zero,zero_mul,add_zero]; exact y 0 D e
    | succ l ih =>
      obtain ⟨_,r,w⟩ := ih (by omega)
      obtain ⟨_,s,f⟩ := y (l+1) _ (e.trans r.sub)
      obtain ⟨_,g,b⟩ := less (si (e.trans (r.seq s).sub) x) (wc (l+1))
        (n := n) (fun t => (z t).isLt.trans n.lt_two_pow_self)
        (fun _ => hl.trans_lt n.lt_two_pow_self)
      obtain ⟨_,d,v⟩ := pMux h b (sv _ sz (s.seq g).sub w) (sv _ sz g.sub f)
      rw [Nat.succ_mul,←Nat.add_assoc]
      refine ⟨_,r.seq ((s.seq g).seq d),?_⟩
      convert v using 1
      funext t
      by_cases hz : (z t).val < l+1
      · simp [hz,min_eq_left hz.le,min_eq_left (Nat.le_of_lt_succ hz)]
      · simp [hz,min_eq_right (le_of_not_gt hz)]
  simpa only [pickP,min_eq_left (Fin.isLt _).le] using step n le_rfl

end
end ExpLUTSaved.Uniform.DecNet
