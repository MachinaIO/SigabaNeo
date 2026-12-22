import PE.ExpLUT.Practical.CircuitUniformOffset
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Adjustable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.KeyNet.Indexed (bin mag point load triple param mass_eq env_lt locate_le)
open Cslib.Probability
variable {S : Type} {G H : Ctx S} {k m n r u : ℕ} {p : Params}
variable {A : S → Spec k} {x y w : S → Extension.Word}

open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Moving ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small)
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.Uniform.KeyNet.Indexed (sliced inflate rejectCost)
open SigabaNeo.Lattices Compact
variable (h : FinitePE.Fits p) {c : S → List Bool}
variable {z : S → ℕ}
def sign (v : Table G A) (b : Word G (fun t => (x t).val))
    (m : Word G (fun t => mag (A t).a (x t) (y t)))
    (l : Net.Fits (fun t => mag (A t).a (x t) (y t)) (wide k+1)) :
    Σ H, Plan G H (signFee k) ×' I (wide k+1) H (fun t => point (A t).a (x t) (y t)) := by
  obtain ⟨_,p,r⟩ := pick v (x := x) b (fun _ i => i%2) (fun i => wc (i.val%2)) (n := 1)
    (fun _ _ _ => Nat.mod_lt _ (by decide)) 47 (by decide)
  have w := iNat (m.up p) l
  obtain ⟨_,s,u⟩ := iMux (r 0) w w.flip
  refine ⟨_,p.seq s,?_⟩
  convert u using 1
  funext t
  simp only [point,mag,bin,Extension.signedPoint,Nat.testBit_zero,Nat.mod_mod,decide_eq_true_eq]
  have aux (i : ℕ) (z : ℤ) : (if i%2 = 0 then -z else z) = (if i%2 = 1 then z else -z) := by
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> simp [e]
  exact aux _ _

def weight (v : Table G A) (m : Word G z) (l : Net.Fits z (wide k+1)) :
    Σ H, Plan G H (weightFee k) ×' Word H (fun t => Extension.mass (z t*(A t).a.inv)) := by
  have b : Net.Fits (fun t : S => (A t).a.inv) 129 := fun _ =>
    (Nat.div_le_self _ _).trans_lt (by unfold Extension.unit; decide)
  obtain ⟨_,p,w⟩ := Net.mul m v.inv l b
  obtain ⟨_,s,v⟩ := Draw.mass_net param w (l.mul b) (by omega)
  simp only [mass_eq]
  exact ⟨_,p.seq s,v⟩

def accept (v : Table G A) (b : Word G (fun t => (x t).val))
    (j : Word G (fun t => (w t).val)) (m : Word G z) (l : Net.Fits z (wide k+1)) :
    Σ H, Plan G H (acceptFee k) ×' Known H (fun t => decide
      ((A t).a.env (bin (A t).a (x t))*(w t).val/Extension.unit < Extension.mass (z t*(A t).a.inv))) := by
  obtain ⟨_,p,r⟩ := weight v m l
  obtain ⟨_,s,y⟩ := pick (v.inc p.sub) (x := x) (b.up p) (fun t => (A t).a.env)
    (fun i => (v.row i).env.up p) (n := 64) (fun t i _ => env_lt (A t).a i) 47 (by decide)
  have e : Net.Fits (fun t => (A t).a.env (bin (A t).a (x t))) 64 := fun t => env_lt (A t).a _
  have f : Net.Fits (fun t => (w t).val) 64 := fun t => (w t).isLt
  obtain ⟨_,u,q⟩ := Net.mul y (j.up (p.seq s)) e f
  have g : Net.Fits (fun t => Extension.mass (z t*(A t).a.inv)) 64 :=
    fun t => by simp only [mass_eq]; exact CDT.mass_lt _ _
  obtain ⟨_,v,c⟩ := less (q.shr 64) (r.up (s.seq u)) (n := 128)
    (fun t => (Nat.div_le_self _ _).trans_lt (e.mul f t)) (g.pad (by decide))
  exact ⟨_,((p.seq s).seq u).seq v,c⟩

def attempt (v : Table G A) {x : S → BitString 192}
    (d : Bits G 192 (fun t => List.ofFn (x t))) :
    Build G (tripleFee k) (I (wide k+1)) (fun t => Extension.one (A t).a (x t)) := by
  let tr (t : S) := Extension.words (List.ofFn (x t))
  obtain ⟨b,b₂,w⟩ := triple d
  obtain ⟨_,p,m,l⟩ := magnitude v (x := fun t => (tr t).1) (y := fun t => (tr t).2.1) b b₂
  obtain ⟨_,s,y⟩ := sign (v.inc p.sub) (x := fun t => (tr t).1) (y := fun t => (tr t).2.1) (b.up p) m l
  obtain ⟨_,u,j⟩ := accept (v.inc (p.seq s).sub) (x := fun t => (tr t).1) (w := fun t => (tr t).2.2)
    (b.up (p.seq s)) (w.up (p.seq s)) (m.up s) l
  have e (t : S) : (point (A t).a (tr t).1 (tr t).2.1).natAbs = mag (A t).a (tr t).1 (tr t).2.1 := by
    unfold point Extension.signedPoint
    split <;> simp only [mag,Int.natAbs_neg,Int.natAbs_natCast]
  refine ⟨_,p.seq (s.seq u),?_,_,sti u.sub y,?_⟩
  · convert j using 1
    funext t
    change (if (A t).a.env (bin (A t).a (tr t).1)*(tr t).2.2.val/Extension.unit <
      Extension.mass ((point (A t).a (tr t).1 (tr t).2.1).natAbs*(A t).a.inv)
      then some (point (A t).a (tr t).1 (tr t).2.1) else none).isSome = _
    rw [e]
    split <;> simp [*]
  intro t
  simp only [Extension.one,Extension.attempt]
  split <;> simp [point,bin,tr]

end Adjustable
end ExpLUTSaved.Uniform
