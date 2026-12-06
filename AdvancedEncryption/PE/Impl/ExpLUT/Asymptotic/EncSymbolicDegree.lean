import PE.Impl.ExpLUT.Prog.EncTightCert
import SigabaNeoStd.Machines.Prog.WeightedPolynomial
import PE.Impl.ExpLUT.Asymptotic.EncFieldDegrees

/-! Weighted clock of a checked encryption phase, for the entire parameter family. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

/-- A successful concrete certificate also establishes that symbolic analysis terminates.
The resulting polynomial bounds the same program for every parameter environment. -/
private theorem present {k} {p : SigabaNeo.Tape.Prog k} {ρ : List ℕ} {σ claim : Asg} {t : ℕ}
    (hc : checkAt ρ p σ claim t = true) :
    (absRun 8 p σ).isSome = true := by
  unfold checkAt at hc
  cases hr : absRun 8 p σ <;> simp_all

def work {k} (p : SigabaNeo.Tape.Prog k) (σ : Asg) : Poly := ((absRun 8 p σ).getD ([],[])).2

def result {k} (p : SigabaNeo.Tape.Prog k) (σ : Asg) : Asg := ((absRun 8 p σ).getD ([],[])).1

theorem phase_layout {k} {p : SigabaNeo.Tape.Prog k} {seed : List ℕ} {σ claim : Asg} {t : ℕ}
    (hc : checkAt seed p σ claim t = true) (ρ : List ℕ) :
    TB p ρ σ (result p σ) ((2*top ρ+3)*pEval ρ (work p σ)) := by
  obtain ⟨⟨reg,w⟩,h⟩ := Option.isSome_iff_exists.mp (present hc)
  intro j u hu l hi ht
  have hd := absRun_sound 8 p h ρ j u hu l hi ht
  simpa only [result,work,h,Option.getD_some] using
    And.intro hd.1 (And.intro (lenBoundT_le_const _ ((noGrow_of_absRun 8 p h).map u) ht) hd.2)

theorem time_le {k j} {p : SigabaNeo.Tape.Prog k} {ρ seed : List ℕ} {σ claim : Asg} {t : ℕ}
    (hc : checkAt seed p σ claim t = true)
    (u : Fin k → Fin j) (hu : Function.Injective u) (l : Fin j → ℕ)
    (hi : ∀ i, l (u i) ≤ bnd ρ σ i) (ht : ∀ z, l z ≤ top ρ) :
    (map u p).timeBoundT l ≤ (2*top ρ+3) * pEval ρ (work p σ) := by
  obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp (present hc)
  rcases z with ⟨reg,w⟩
  simpa only [work,h,Option.getD_some] using (absRun_sound 8 p h ρ j u hu l hi ht).2

/-- Charge the checked sweep polynomial at the family dimensions of the machine. -/
theorem phase_clock_degree {k j d} {p : SigabaNeo.Tape.Prog k}
    {ρ : ℕ → List ℕ} {seed : List ℕ} {σ claim : Asg} {t : ℕ}
    (hc : checkAt seed p σ claim t = true) (u : Fin k → Fin j) (hu : Function.Injective u)
    (he : Degrees ρ [6,2,1,2,0,3]) (hd : pDegree [6,2,1,2,0,3] (work p σ) ≤ d)
    (l : ℕ → Fin j → ℕ) (hi : ∀ n i, l n (u i) ≤ bnd (ρ n) σ i)
    (ht : ∀ n i, l n i ≤ top (ρ n)) :
    PolyCost (fun n => (map u p).timeBoundT (l n)) (6+d) := by
  have topCost : PolyCost (fun n => top (ρ n)) 6 := he.head
  have perSweep := ((PolyCost.const 2).mul topCost).add (PolyCost.const 3)
  exact (perSweep.mul ((he.polyCost (work p σ)).weaken hd)).mono
    (fun n => time_le hc u hu _ (hi n) (ht n))

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree

namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym AdvancedEncryption.ExpLUT.Prog.EncW
open AdvancedEncryption.ExpLUT.Prog.EncTight
open SigabaNeo.Lattices.Algo.NegaG
open SigabaNeo SigabaNeo.Encode AdvancedEncryption.ExpLUT.Prog

/-- The two literal slots may contain arbitrary input before the first round. -/
def openSlots (σ : Asg) (a b : ℕ) := aSet (aSet σ a pTop) b pTop

noncomputable def inputs (M n : ℕ) : List ℕ :=
  let D := dims n
  [M, D.N, D.K, gD D, 2^D.b, D.mb + D.K]

theorem input_degrees {m : ℕ → ℕ} (hm : PolyCost m 6) :
    Degrees (fun n => inputs (m n) n) [6,2,1,2,0,3] := by
  have hN : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
  have hK : PolyCost (fun n => (dims n).K) 1 := ⟨65536,fun n => by simp [dims,modulusBits]⟩
  have hG : PolyCost (fun n => gD (dims n)) 2 := by
    unfold gD SigabaNeo.Lattices.gGen
    exact (PolyCost.const 1).add (((PolyCost.const 2).mul hN).mono fun _ => Nat.div_le_self ..)
  have hS : PolyCost (fun n : ℕ => n+1) 1 := ⟨1,by simp⟩
  have hC : PolyCost (fun n => (dims n).mb + (dims n).K) 3 :=
    (((PolyCost.const 3).mul (hN.mul hK)).add ((PolyCost.const 408).mul hS)).add hK
  exact .cons hm <| .cons hN <| .cons hK <| .cons hG <| .cons (PolyCost.const (2^22)) <|
    .cons hC .nil

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
