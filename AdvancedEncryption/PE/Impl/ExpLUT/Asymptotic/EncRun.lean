import SigabaNeoStd.Machines.Prog.FrameFamilyCost
import SigabaNeoStd.Machines.Prog.FamilyCost

/-! Named clock and output bounds for stages of the compiled ExpLUT encryptor. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg Cslib

structure RunEstimate {k : ℕ} (p : ℕ → XProg k) (m : ℕ → ℕ) where
  time : ℕ → ℕ
  output : ℕ → ℕ
  time_poly : PolynomiallyBounded time
  output_poly : PolynomiallyBounded output
  sound : ∀ n, Ph (p n) (fun _ => m n) (time n) (fun _ => output n)

abbrev FamilyRun {k} (p : ℕ → XProg k) :=
  (m : ℕ → ℕ) → PolynomiallyBounded m → RunEstimate p m

def FamilyRun.seq {k} {p q : ℕ → XProg k} (hp : FamilyRun p) (hq : FamilyRun q) :
    FamilyRun (fun n => .seq (p n) (q n)) := fun m hm =>
  let a := hp m hm
  let b := hq a.output a.output_poly
  ⟨_,_,a.time_poly.add b.time_poly,b.output_poly, fun n => (a.sound n).seq (b.sound n)⟩

def FamilyRun.frame {j k} (e : Fin j ↪ Fin k) {p : ℕ → XProg j} (h : FamilyRun p) :
    FamilyRun (fun n => .frame e (p n)) := by
  intro m hm
  let a := h m hm
  refine ⟨a.time,_,a.time_poly,hm.max a.output_poly,fun n l hl => ?_⟩
  have hh := a.sound n (fun i => l (e i)) (fun i => hl (e i))
  refine ⟨hh.1,fun i => ?_⟩
  change embedF e l _ i ≤ _
  rcases embedF_cases e l _ i with ⟨_,he⟩ | ⟨j,_,he⟩
  · exact he.trans_le ((hl _).trans (le_max_left ..))
  · exact he.trans_le ((hh.2 j).trans (le_max_right ..))

def FamilyRun.stable {k} (p : Tape.Prog k) (h : p.NoGrow) : FamilyRun (fun _ => .prog p) := by
  intro m hm
  refine ⟨fun n => p.tbC*(m n+1)^p.tbD,m,by fun_prop,hm,fun n l hl => ?_⟩
  exact ⟨((Tape.Prog.timeBoundT_mono p hl).trans (Tape.Prog.timeBoundT_const_le p _)).trans
    (Tape.Prog.timeBound_le p h _),Tape.Sym.lenBoundT_le_const p h hl⟩

/-- Clock and output degrees for every input tape budget of the specified degree. -/
def FamilyRun.Degrees {k} {p : ℕ → XProg k} (r : FamilyRun p) (input clock output : ℕ) :=
  ∀ {m : ℕ → ℕ}, PolyCost m input → ∀ hm, PolyCost (r m hm).time clock ∧
    PolyCost (r m hm).output output

theorem FamilyRun.Degrees.seq {k} {p q : ℕ → XProg k} {u : FamilyRun p} {v : FamilyRun q}
    {i a b c d : ℕ} (hu : u.Degrees i a b) (hv : v.Degrees b c d) :
    (u.seq v).Degrees i (max a c) d := by
  intro m h hm
  obtain ⟨ht,hl⟩ := hu h hm
  obtain ⟨ut,ul⟩ := hv hl _
  exact ⟨ht.add ut,ul⟩

end AdvancedEncryption.ExpLUT.Asymptotic
