import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftHint
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadTape

/-!
# From the guarded buffers to the first octet of the lift sampler

The floor is computed by the conversion and correction instructions.
The two directed reciprocals and the lane mask remain live when the
kernel enters the proposal loop at instruction 225.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Lift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine coeff rows accepted modulus)
open LiftConvert (converted)
open Reciprocal (lifted)

variable {p : Params} {t : Id p} {s : Thread} {x a : ℕ}
    {R : WriteSet} {N : Mem}

def divided (t : Id p) (x a : ℕ) : SymRegs :=
  let v := Entry.gap x a
  (148,u (ofInt 64 (-(v:ℤ) / 2013265921)))::
    (150,u (-(v:ℤ) % 2013265921).toNat)::(165,0)::(154,0)::
    LiftHint.hinted v (converted v (accepted t x a))

def initial (t : Id p) (x a : ℕ) : SymRegs :=
  Read.prepared p.out.addr (rows+coeff t) t.2.val ++ lifted (divided t x a)

private theorem protected_fix (t : Id p) (x a : ℕ) :
    ∀ r ∈ converted (Entry.gap x a) (accepted t x a), LiftFix.written r.1 = false := by
  intro r m
  simp only [converted,List.mem_cons] at m
  rcases m with rfl|rfl|m
  · rfl
  · rfl
  · have := LiftConvert.accepted_low t x a r m
    simp only [LiftFix.written,Bool.or_eq_false_iff,Bool.and_eq_false_imp,
      beq_eq_false_iff_ne,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

private theorem protected_pair (t : Id p) (x a : ℕ) :
    ∀ r ∈ divided t x a, r.1 < 166 ∨ 185 < r.1 := by
  intro r m
  simp only [divided,LiftHint.hinted,converted,List.mem_cons] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|m
  all_goals first | exact .inl (Nat.lt_of_sub_eq_succ rfl)
                  | exact .inl ((LiftConvert.accepted_low t x a _ m).trans (by decide))

theorem prepare (hx : x < modulus) (ha : a < modulus) (hs : Abs s 37 (accepted t x a)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 225 (initial t x a) ∧ Live (initial t x a) (Read.round t 0) := by
  let v := Entry.gap x a
  obtain ⟨c,convert,hc⟩ := LiftConvert.lift (R := R) (N := N) hx ha hs
  obtain ⟨d,fix,hd⟩ := LiftHint.floor (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) LiftHint.code LiftFix.code (Entry.window t) (protected_fix t x a)
    (v := v) rfl rfl (Entry.gap_lt hx ha) hc
  obtain ⟨e,inv,he⟩ := Reciprocal.lift (R := R) (M := (machine p).init) (N := N)
    (Entry.code t) Reciprocal.lift_code (Entry.window t) (protected_pair t x a) hd
  have live : Live (lifted (divided t x a)) (Read.context t) :=
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨z,setup,hz,ready⟩ := Read.prepare (R := R) (N := N) he live rfl
  exact ⟨z,convert.before (fix.before (inv.before setup)),hz,ready⟩

theorem enter {tgt ap : ℕ → ℕ} {st : ℕ} (h : Entry.Input p tgt st ap)
    (ro : ∀ n i, R (.byte n none i)) (active : Entry.Active t)
    (hx : tgt (coeff t) < modulus) (ha : ap (coeff t) < modulus) (hz : st = 0)
    (ht : ∀ l, p.target.field 4 (coeff t) l → R l)
    (hs : ∀ l, p.draw.field 4 Entry.statusIndex l → R l)
    (hr : ∀ l, p.draw.field 4 (Entry.apIndex+coeff t) l → R l) :
    let regs := initial t (tgt (coeff t)) (ap (coeff t))
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 225 regs ∧ Live regs (Read.round t 0) := by
  obtain ⟨s,boot,ok⟩ := Entry.arrive (N := N) h ro active hx hz ht hs hr
  obtain ⟨z,path,e,r⟩ := prepare (N := N) (R := R) hx ha ok
  exact ⟨z,boot.before path,e,r⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Lift
