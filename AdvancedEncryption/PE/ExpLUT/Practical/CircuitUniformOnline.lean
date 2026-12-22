import PE.ExpLUT.Practical.CircuitUniformSwitchEncoder

/-! Builder and numeric encoder have fixed transition tables for
one arithmetic layout. Neither receives program blocks on the input.
The bound n can be chosen independently of every actual query. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

variable {n k : ℕ}
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

open Switch (Encoder)
open RationalTape (describe encWork)

def order (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :=
  encWork (Cached.payload p d t s j)

def arithmetic (k : ℕ) := describe p (baseData a).data.bits k

theorem online (B : Builder) (D : Encoder) (k : ℕ) :
    let L := Switch.board h (ready z a) k
    let G := B.installed L
    let F := D.installed (arithmetic a k)
    PolyCost (fun n => (G n).cost) B.e ∧ PolyCost (fun n => (F n).cost) D.e ∧
    Virtual.Charges (shared h z a k) 6 1 ∧
    PolyCost (fun n => (binary h z a k n).length) 6 ∧
    (∀ n, (G n).Deterministic ∧ (F n).Deterministic ∧ (G n).descLen = (G 0).descLen ∧
      (F n).descLen = (F 0).descLen ∧
      (G n).run (encUnary n) = PMF.pure (binary h z a k n)) ∧
    ∀ (n t : ℕ) (ht : 0 < t) (s : Schedule) (y : Admits k s),
      t ≤ n → s.extra+s.retries ≤ n → ∀ j,
      let x := order p d t s j
      let w := (F x.length).run x
      let g := (G n).run (encUnary n)
      let b := execute h z a k n t s j
      w = PMF.pure (header z a y t j) ∧
      w.bind (fun r => g.bind (fun u => (Switch.load u).run r)) = PMF.pure b ∧
      Result (fun _ => Switch.load (binary h z a k n)) (header z a y t j)
        b (select (protocol h z ht s) j) := by
  refine ⟨B.install_cost _,D.cost _,Switch.fixed_cost _,(Switch.fixed_builder _ B).2.2.1,
    fun n => ⟨B.install_deterministic _ _,D.deterministic _ _,B.install_constant _ _,
      D.constant _ _,B.unary _ _⟩,?_⟩
  intro n t ht s y hn hr j
  have v := Switch.dual h (ready z a) B D (task z a ht y j) hn hr
  rw [destination] at v
  dsimp only
  rw [order,Cached.payload_eq,execute_eq h z a s y ht hn hr,binary,Switch.load_ok]
  exact ⟨v.1,v.2.2⟩

theorem fixed_pair :
    ∃ (B : Builder) (D : Encoder),
    ∀ (p : Params) (P : Profile p) (d : ℕ) (h : Fits p) (z : Initialized P factors)
      (a : Matches (profileData p d) P) (k : ℕ),
      let G := B.installed (Switch.board h (ready z a) k)
      let F := D.installed (arithmetic a k)
      PolyCost (fun n => (G n).cost) B.e ∧ PolyCost (fun n => (F n).cost) D.e ∧
      Virtual.Charges (shared h z a k) 6 1 ∧
      ∀ (n t : ℕ) (ht : 0 < t) (s : Schedule) (y : Admits k s),
        t ≤ n → s.extra+s.retries ≤ n → ∀ j,
        let x := order p d t s j
        let r := (F x.length).run x
        let g := (G n).run (encUnary n)
        let b := execute h z a k n t s j
        r.bind (fun w => g.bind (fun u => (Switch.load u).run w)) = PMF.pure b ∧
        Result (fun _ => Switch.load (binary h z a k n)) (header z a y t j)
          b (select (protocol h z ht s) j) := by
  obtain ⟨B⟩ := Switch.available
  obtain ⟨D⟩ := Switch.encoder
  refine ⟨B,D,?_⟩
  intro p P d h z a k
  have u := online h z a B D k
  exact ⟨u.1,u.2.1,u.2.2.1,fun n t ht s y l r j => (u.2.2.2.2.2 n t ht s y l r j).2⟩

end ExpLUTSaved.Uniform.Tables
