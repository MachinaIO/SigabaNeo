import PE.ExpLUT.Practical.CircuitFast.Apply

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}
open FastTransform
variable (L : Static P k) (d : ℕ) (h : FinitePE.Fits p)
theorem conjRoot {d i : ℕ} (hi : i<2*n+2^(d+1)) :
    C (twBits n d) G (fun _ => starRow (roots n d) i) := by
  have a : C (twBits n d) G (fun _ => roots n d i) := rootWire hi
  exact ⟨a.1,rNeg a.2⟩

def invBits (p : Params) (k d : ℕ) := runBits (transWidth p k d) p.n d
def centerWidth (p : Params) (k d : ℕ) := invBits p k d+twBits p.n d+1+p.n
def invCost (p : Params) (k d : ℕ) :=
  runCost (transCost p k d) (transWidth p k d) p.n d + 0 + timesC (invBits p k d) (twBits p.n d)
def centerCost (p : Params) (k d : ℕ) := invCost p k d+quoI (centerWidth p k d)

include L h
theorem centerNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW P G X)
    (i : Coordinate p) : IP G (centerCost p k d) (centerWidth p k d)
      (fun t => rawCenters d (A t) P (X t) i) := by
  let T (t : S) := applyQ d (A t) P (seedQ d P (X t)) i.1
  let V (t : S) := beforeDiv d (T t) i.2
  have a := runNet (x:=fun t => readRow (T t)) (w:=starRow (roots p.n d)) (d:=d) (n:=p.n)
    (fun j _ => rawAt (x:=T) (transNet L d h w x i.1) j) (fun _ hj => conjRoot hj) i.2
  have z := cTimes a (cv (conjRoot (i:=i.2.val) (n:=p.n) (d:=d) (lt_of_lt_of_le i.2.isLt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _)))))
  have f : CP G (invCost p k d) (centerWidth p k d) V := by
    intro D e
    obtain ⟨_,q,y⟩ := z D e
    exact ⟨_,q,y.expand (Nat.le_add_right _ _)⟩
  apply f.thenDo
  intro D _ y
  obtain ⟨a,v,g⟩ := y.1
  have hn : (p.n : ℤ).natAbs < 2^centerWidth p k d := by
    rw [Int.natAbs_natCast]
    exact p.n.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨_,r,z⟩ := divideI v (iconst p.n hn)
  refine ⟨_,r,?_⟩
  convert z using 1
  funext t
  rw [centers_all L.precision L.grid]
  change trunc ((V t).re / p.n * 2^64) = _
  dsimp only at g
  rw [←g,←trunc_div (a t) p.n (by exact_mod_cast h.hn.ne')]
  unfold decode
  push_cast
  congr 1
  field_simp


end
end ExpLUTSaved.KeyNet.Fast
