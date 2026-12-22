import PE.ExpLUT.Practical.CircuitUniformKeyBins

/-! Physical indexed candidate. The signed cutoff follows the first
accepted triple rather than filtering triples before selection. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}
namespace Indexed
variable {x y w : S → Extension.Word}

def bin (a : Extension.Profile) (x : Extension.Word) := Extension.locate a x 47
def mag (a : Extension.Profile) (x y : Extension.Word) := a.start (bin a x)+y.val%a.step
def point (a : Extension.Profile) (x y : Extension.Word) :=
  Extension.signedPoint a (bin a x) (y.val%a.step)

def magCost (k : ℕ) := scan 47 k+64*modStep 64+(k+1)*5
def signCost (k : ℕ) := scan 47 1+((k+1)*3+(k+1)*3)
def weightCost (k : ℕ) := (k+1)*((k+1+129)*8)+CDT.massCost (k+1+129)
def acceptCost (k : ℕ) := weightCost k+scan 47 64+64*(128*8)+128*4
def tripleCost (k : ℕ) := magCost k+(signCost k+acceptCost k)

def magnitude (a : Extension.Profile)
    (b : Word G (fun t => (x t).val)) (d : Word G (fun t => (y t).val)) :
    Σ H, Plan G H (magCost (span a)) ×' Word H (fun t => mag a (x t) (y t)) ×'
      Net.Fits (fun t => mag a (x t) (y t)) (span a+1) := by
  obtain ⟨_,p,r⟩ := scanNet a (x := x) b a.start (base_lt a) 47 (by decide)
  obtain ⟨_,s,w⟩ := offsetNet a (x := y) (d.up p)
  have l : Net.Fits (fun t => a.start (bin a (x t))) (span a) :=
    fun t => base_lt a _ ((locate_le _ _ 47).trans_lt (by decide))
  have e : Net.Fits (fun t => (y t).val%a.step) 64 :=
    fun t => (Nat.mod_le _ _).trans_lt (y t).isLt
  have m := l.add (e.pad (wide a))
  obtain ⟨_,u,j⟩ := Net.add (r.up s) w m
  exact ⟨_,(p.seq s).seq u,j,m⟩

variable {z : S → ℕ}
def sign (b : Word G (fun t => (x t).val))
    (m : Word G (fun t => mag a (x t) (y t)))
    (l : Net.Fits (fun t => mag a (x t) (y t)) (span a+1)) :
    Σ H, Plan G H (signCost (span a)) ×' I (span a+1) H (fun t => point a (x t) (y t)) := by
  obtain ⟨_,p,r⟩ := scanNet a (x := x) b (fun i => i%2) (k := 1)
    (fun _ _ => Nat.mod_lt _ (by decide)) 47 (by decide)
  have w := iNat (m.up p) l
  obtain ⟨_,s,u⟩ := iMux (r 0) w w.flip
  refine ⟨_,p.seq s,?_⟩
  convert u using 1
  funext t
  simp only [point,mag,bin,Extension.signedPoint,Nat.testBit_zero,Nat.mod_mod,decide_eq_true_eq]
  have aux (i : ℕ) (z : ℤ) : (if i%2 = 0 then -z else z) = (if i%2 = 1 then z else -z) := by
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> simp [e]
  exact aux _ _

def weight (a : Extension.Profile) (m : Word G z) (l : Net.Fits z (span a+1)) :
    Σ H, Plan G H (weightCost (span a)) ×' Word H (fun t => Extension.mass (z t*a.inv)) := by
  have b : Net.Fits (fun _ : S => a.inv) 129 := fun _ =>
    (Nat.div_le_self _ _).trans_lt (by unfold Extension.unit; decide)
  obtain ⟨_,p,w⟩ := Net.mul m (wc a.inv) l b
  obtain ⟨_,s,v⟩ := Draw.mass_net param w (l.mul b) (by omega)
  simp only [mass_eq]
  exact ⟨_,p.seq s,v⟩

def accept (a : Extension.Profile) (b : Word G (fun t => (x t).val))
    (j : Word G (fun t => (w t).val)) (m : Word G z) (l : Net.Fits z (span a+1)) :
    Σ H, Plan G H (acceptCost (span a)) ×' Known H (fun t => decide
      (a.env (bin a (x t))*(w t).val/Extension.unit < Extension.mass (z t*a.inv))) := by
  obtain ⟨_,p,r⟩ := weight a m l
  obtain ⟨_,s,y⟩ := scanNet a (x := x) (b.up p) a.env (fun i _ => env_lt a i) 47 (by decide)
  have e : Net.Fits (fun t => a.env (bin a (x t))) 64 := fun _ => env_lt _ _
  have f : Net.Fits (fun t => (w t).val) 64 := fun t => (w t).isLt
  obtain ⟨_,u,q⟩ := Net.mul y (j.up (p.seq s)) e f
  have g : Net.Fits (fun t => Extension.mass (z t*a.inv)) 64 :=
    fun t => by simp only [mass_eq]; exact CDT.mass_lt _ _
  obtain ⟨_,v,c⟩ := less (q.shr 64) (r.up (s.seq u)) (n := 128)
    (fun t => (Nat.div_le_self _ _).trans_lt (e.mul f t)) (g.pad (by decide))
  exact ⟨_,((p.seq s).seq u).seq v,c⟩

def attempt (a : Extension.Profile) {x : S → BitString 192}
    (d : Bits G 192 (fun t => List.ofFn (x t))) :
    Build G (tripleCost (span a)) (I (span a+1)) (fun t => Extension.one a (x t)) := by
  let tr (t : S) := Extension.words (List.ofFn (x t))
  obtain ⟨b,v,w⟩ := triple d
  obtain ⟨_,p,m,l⟩ := magnitude a (x := fun t => (tr t).1) (y := fun t => (tr t).2.1) b v
  obtain ⟨_,s,y⟩ := sign (b.up p) m l
  obtain ⟨_,u,j⟩ := accept a (x := fun t => (tr t).1) (w := fun t => (tr t).2.2)
    (b.up (p.seq s)) (w.up (p.seq s)) (m.up s) l
  have e (t : S) : (point a (tr t).1 (tr t).2.1).natAbs = mag a (tr t).1 (tr t).2.1 := by
    unfold point Extension.signedPoint
    split <;> simp only [mag,Int.natAbs_neg,Int.natAbs_natCast]
  refine ⟨_,p.seq (s.seq u),?_,_,sti u.sub y,?_⟩
  · convert j using 1
    funext t
    change (if a.env (bin a (tr t).1)*(tr t).2.2.val/Extension.unit <
      Extension.mass ((point a (tr t).1 (tr t).2.1).natAbs*a.inv)
      then some (point a (tr t).1 (tr t).2.1) else none).isSome = _
    rw [e]
    split <;> simp [*]
  intro t
  simp only [Extension.one,Extension.attempt]
  split <;> simp [point,bin,tr]

end Indexed
end
end ExpLUTSaved.Uniform.KeyNet
