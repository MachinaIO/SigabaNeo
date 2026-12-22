import PE.ExpLUT.Practical.CircuitFast.Center

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)
open PreimageSampling SpectralSampler
variable {p : Params} {P : Profile p} {I : Input p} {x : Seeds P}
open BVExpr

/-- A balanced assignment tree for a finite packed vector, with absolute
indices at branches. Only elements in the indicated interval are accessed. -/
def range (f : ℕ → PackedBitVec) : ℕ → ℕ → ℕ → Assignment
  | 0,l,_ => .leaf (f l)
  | k+1,l,n => if n ≤ 1 then .leaf (f l)
    else .branch (l+n/2) (range f k l (n/2)) (range f k (l+n/2) (n-n/2))

theorem range_ok (f : ℕ → PackedBitVec) {k l n i : ℕ}
    (hk : n ≤ k) (hi : l ≤ i) (hu : i < l+n) :
    (range f k l n).get i = f i := by
  unfold BVExpr.Assignment.get
  rw [Lean.RArray.get_eq_getImpl]
  induction k generalizing l n with
  | zero => omega
  | succ k ih =>
    rw [range]
    split
    · rw [Lean.RArray.getImpl,show l = i by omega]
    rw [Lean.RArray.getImpl]
    split <;> apply ih <;> omega

def pack {n : ℕ} (f : Fin n → PackedBitVec) : Assignment :=
  range (fun i => if h : i < n then f ⟨i,h⟩ else default) n 0 n

theorem pack_ok {n : ℕ} (f : Fin n → PackedBitVec) (i : Fin n) :
    (pack f).get i.val = f i := by
  unfold pack
  rw [range_ok _ (k:=n) (n:=n) le_rfl (Nat.zero_le i.val) (by simp),dite_eq_left i.isLt]

def signed (z : ZMod n) : PackedBitVec := ⟨BitVec.ofInt (n.size+1) z.valMinAbs⟩
def arg (n i : ℕ) : ZExpr := ⟨n.size,.var i⟩

theorem arg_ok [NeZero n] {f : Fin m → PackedBitVec} (i : Fin m) (z : ZMod n)
    (e : f i = signed z) : (arg n i.val).value (pack f) = z.valMinAbs := by
  have b := (z.natAbs_valMinAbs_le.trans (Nat.div_le_self n 2)).trans_lt (Nat.lt_size_self n)
  let read (a : PackedBitVec) : BitVec (n.size+1) := if h : a.w = n.size+1 then h ▸ a.bv else a.bv.truncate _
  change (read ((pack f).get i.val)).toInt = _
  rw [pack_ok,e]
  simp only [read,signed,↓reduceDIte,BitVec.toInt_ofInt]
  exact ZExpr.noWrap b

abbrev Slots (p : Params) :=
  ((Fin p.mBar × Fin p.tau) × Fin p.n) ⊕ Fin (p.mB*p.n)
def count (p : Params) := (p.mBar*p.tau)*p.n+p.mB*p.n
def order (p : Params) : Slots p ≃ Fin (count p) :=
  (Equiv.sumCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

def slotValue (I : Input p) (x : Seeds P) : Slots p → PackedBitVec
  | .inl ((a,k),i) => signed (I.T a k i)
  | .inr i => signed (x i)

def values (I : Input p) (x : Seeds P) := slotValue I x ∘ (order p).symm
def assign (I : Input p) (x : Seeds P) := pack (values I x)
def trapArgs (p : Params) : TrapInput p :=
  fun a k i => arg p.q (order p (.inl ((a,k),i))).val
def seedArgs (P : Profile p) : SeedInput p :=
  fun i => arg (2*P.seedCut+1) (order p (.inr i)).val

theorem trapArgs_ok [NeZero p.q] (I : Input p) (x : Seeds P) (a k i) :
    (trapArgs p a k i).value (assign I x) = (I.T a k i).valMinAbs := by
  apply arg_ok
  simp [values,slotValue]

theorem seedArgs_ok (I : Input p) (x : Seeds P) (i) :
    (seedArgs P i).value (assign I x) = (x i).valMinAbs := by
  apply arg_ok
  simp [values,slotValue]

end
end ExpLUTSaved.KeyNet.Fast.Emit
