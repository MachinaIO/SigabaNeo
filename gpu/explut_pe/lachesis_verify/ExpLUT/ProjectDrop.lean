import ExpLUT.ProjectScale
import ExpLUT.ProjectALU

/-! One high modulus is dropped from all lower towers. The compiler shares the sign bit of the selected residue among those operations. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


variable {p : Column} {s : S} {e : E} {cut tail tr} {i n j : Nat}

def sign (p : Column) (i n : Nat) :=
  lt (shr (p.modulus (7-n)) 1) (p.value i n (7-n))
def test (n j : Nat) : Code :=
  if j=0 then [(none,Instr.alu (.setp .lt 64 false) (base n j+9)
    [.reg (start n),.reg (vr n (7-n))])] else []
def Input (p : Column) (s : S) (i n j : Nat) :=
  p.State s i n ∧
  (j=0 → s.regs (start n) = some (shr (p.modulus (7-n)) 1)) ∧
  (0<j → s.regs (start n+10) = some (sign p i n)) ∧
  ∀ z < j, s.regs (vr (n+1) z) = some (p.value i (n+1) z)

private theorem below (hn : n<4) :
    228 < start n ∧ (∀ z < 8, qreg z < start n) ∧ (∀ z < 8-n, vr n z < start n) := by
  interval_cases n <;> simp [qreg,vr,start] <;> constructor <;> intro z hz <;> (try split_ifs) <;> omega

private theorem compare (_hj : j<7-n) (_hn : n<4)
    (half : j=0 → s.regs (start n) = some (shr (p.modulus (7-n)) 1))
    (flag : 0<j → s.regs (start n+10) = some (sign p i n))
    (res : s.regs (vr n (7-n)) = some (p.value i n (7-n)))
    (cont : ∀ t : S, (∀ z : Nat, z < base n j+9 → t.regs z=s.regs z) →
      t.regs (start n+10) = some (sign p i n) → Cert e cut t tail tr) :
    Cert e cut s (test n j ++ tail) tr := by
  by_cases zero : j=0
  · subst j
    have a := half rfl
    simp only [test,ite_true,List.cons_append,List.nil_append]
    lowerALU
    refine cont _ ?_ ?_
    · intro z hz; simp (disch := omega) only [nextReg,peek]
    · rw [show start n+10=base n 0+9 by simp [base]]
      simp only [nextReg,atReg]; rfl
  · rw [test,ite_eq_right zero,List.nil_append]
    exact cont s (fun _ _ => rfl) (flag (by omega))

end Projection
open Projection

theorem projection_drop {p : Column} {s : S} {e : E} {cut tail tr} {i n j : Nat}
    (ok : p.Good) (hn : n<4) (hj : j<7-n) (st : Projection.Input p s i n j)
    (cont : ∀ t, Projection.Input p t i n (j+1) → Cert e cut t tail tr) :
    Cert e cut s (Projection.step n j ++ tail) (p.inverses n j ++ tr) := by
  obtain ⟨⟨low,qs,vs⟩,half,flag,prior⟩ := st
  have ring := low.1.1.1.1.1.2.1
  change s.regs (MulTail.root p.L) = some p.ring at ring
  rw [ok.shape] at ring
  change s.regs 19 = some p.ring at ring
  have room := ok.ready.table
  obtain ⟨size,qbelow,vbelow⟩ := Projection.below hn
  have a := qbelow j (by omega)
  have b := qbelow (7-n) (by omega)
  have c := vbelow j (by omega)
  have d := vbelow (7-n) (by omega)
  have q := ok.q j (by omega)
  have r := ok.q (7-n) (by omega)
  have baseGt : start n < base n j := by unfold base; omega
  have out : base n j+8 < start n+11+21*j := by unfold base; split <;> omega
  have ne : 0 < p.modulus j := by omega
  have width : p.modulus j < B := q.2.trans (by decide)
  have weight := ok.div (7-n) (by omega) j hj
  change Cert e cut s (((minusCode (base n j) (vr n j) (qreg (7-n)) (vr n (7-n))
      (qreg j) (off n j) ++ test n j) ++
      closing (start n+11+21*j) (base n j) (qreg j) (start n+10)) ++ tail) _
  rw [List.append_assoc (minusCode .. ++ _),List.append_assoc (minusCode ..)]
  refine projection_sub (W := p.inv (7-n) j) (by omega) (by unfold off; omega) ne width ring
    (vs j (by omega)) (qs _ (by omega)) (vs _ (by omega)) (qs j (by omega)) ?_
  intro t _ keep values
  refine Projection.compare hj hn (fun he => (keep _ baseGt).trans (half he))
    (fun h => (keep _ (by unfold base; split <;> omega)).trans (flag h))
    ((keep _ (by omega)).trans (vs _ (by omega))) ?_
  intro u kept cmp
  have below (z : Nat) (hz : z < base n j) := (kept z (by omega)).trans (keep z hz)
  refine projection_close (by omega) (projection_value ok i n (by omega))
    (projection_value ok i n (by omega)) (r.2.trans (by decide)) (by unfold B; omega) weight
    ((kept _ (by omega)).trans values.1) ((kept _ (by omega)).trans values.2.1)
    ((kept _ (by omega)).trans values.2.2.1) ((kept _ (by omega)).trans values.2.2.2)
    ((below _ (by omega)).trans (qs j (by omega))) cmp (rest := tr) ?_
  intro v _ retain value
  have same (z : Nat) (hz : z < base n j) : v.regs z = s.regs z :=
    (retain z (by omega)).trans (below z hz)
  refine cont _ ⟨⟨projection_low low (fun z hz => same z (by omega)),?_,?_⟩,
    (fun h => by omega),fun _ => (retain _ (by omega)).trans cmp,?_⟩
  · intro z hz
    exact (same _ (by have := qbelow z hz; omega)).trans (qs z hz)
  · intro z hz
    exact (same _ (by have := vbelow z hz; omega)).trans (vs z hz)
  · intro z hz
    by_cases eq : z=j
    · subst z
      rw [show vr (n+1) j = start n+11+21*j+11 by simp [vr]; omega]
      exact value
    · exact (same _ (by simp [vr,base]; split <;> omega)).trans (prior z (by omega))

#print axioms projection_drop
end ExpLUT
