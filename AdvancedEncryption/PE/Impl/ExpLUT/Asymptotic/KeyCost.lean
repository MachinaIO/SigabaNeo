import SigabaNeoStd.Machines.Prog.TableCost
import SigabaNeoStd.Machines.Prog.PolynomialWitness
import PE.Impl.ExpLUT.Asymptotic.KeyBranches
import PE.Impl.ExpLUT.Asymptotic.KeyHonestAttempt
import SigabaNeoStd.Machines.Prog.FamilyCost
import SigabaNeoStd.Machines.Prog.FrameFamilyCost

/-! Cost of the guarded compiled KeyGen, including malformed inputs and the output frame. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyCore
open AdvancedEncryption.ExpLUT.Prog.KeyTime AdvancedEncryption.ExpLUT.Prog.EncW
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem parse_bound (M : ℕ) : UBP parse M (10000*(M+1)^2) (8*M) := by
  have h1 := EncW.ubp_unfr_mapped (EncIO.parseMap 4) M
  have h2 := EncW.ubp_unfr_mapped (EncIO.parseMap 1) (2 * M)
  have h3 := EncW.ubp_unfr_mapped (EncIO.parseMap 5) (2 * (2 * M))
  have h4 := ubp_prim0 (.copy (0 : Fin 105) 1) rfl (2 * (2 * (2 * M)))
  have h5 := ubp_prim0 (.copy (1 : Fin 105) 5) rfl (2 * (2 * (2 * M)))
  have h6 := ubp_prim0 (.clear (4 : Fin 105)) rfl (2 * (2 * (2 * M)))
  have h7 := ubp_prim0 (.clear (5 : Fin 105)) rfl (2 * (2 * (2 * M)))
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).mono
    (by unfold unfrT; nlinarith) (by omega)

theorem frame_bound (M : ℕ) : XBound frameKeyP M (1000*(M+1)^2) (3*M+1) := by
  have hp := (ubp_prim0 (.copy (1 : Fin 105) 0) rfl M).seq
    (ubp_prim0 (.clear 0) rfl M)
  have hc := ubp_prim0 (.copy (2 : Fin 105) 1) rfl M
  have hcounter := ubp_prim0 (.copy (3 : Fin 105) 1) rfl M
  have hb : ∀ M, UBP outFrameBody105 M (10 * (M + 3)) (M + 2) := fun M => by
    have h := (ubp_prim (.snoc (0 : Fin 105) true) M).seq
      ((ubp_prim (.snocHead 0 2) (M + 1)).seq (ubp_prim0 (.tail 2) rfl (M + 1 + 1)))
    exact h.mono (by omega) (by omega)
  have hl := ubp_loop (3 : Fin 105) outFrameBody105 2 _ hb M
  have he := (ubp_prim (.snoc (0 : Fin 105) false) (M + 2 * M)).seq
    (ubp_prim0 (.clear 2) rfl (M + 2 * M + 1))
  have hlast := ubp_prim0 (.clear (1 : Fin 105)) rfl (M + 2 * M + 1)
  have h := hp.seq ((hc.seq ((hcounter.seq hl).seq he)).seq hlast)
  have hb' := h.mono (by nlinarith : _ ≤ 1000*(M+1)^2) (by omega : _ ≤ 3*M+1)
  intro ℓ hℓ
  have e1 : XProg.timeBoundT frameKeyP ℓ = timeBoundT outFrameP105 ℓ := rfl
  have e2 : XProg.lenBoundT frameKeyP ℓ = lenBoundT outFrameP105 ℓ := rfl
  rw [e1, e2]
  exact hb' ℓ hℓ


private theorem parse_run : XProg.PolyRun (fun _ => .prog parse) := by
  intro m hm
  exact ⟨_, _, (by fun_prop : PolynomiallyBounded (fun n => 10000*(m n+1)^2)),
    (PolynomiallyBounded.const 8).mul hm, fun n => xbound_prog (parse_bound (m n))⟩

private theorem check_run : XProg.PolyRun (fun _ => .prog checkP) := by
  intro m hm
  let s n := m n + predLen + 1
  have hs : PolynomiallyBounded s := (hm.add (.const _)).add (.const _)
  refine ⟨fun n => (12*predLen+6*s n+120)*(2*s n+5),s,by fun_prop,hs,fun n l hl => ?_⟩
  exact bounds_checkP (S := s n) (by dsimp [s]; omega) (by dsimp [s]; omega) l
    (fun i => (hl i).trans (by dsimp [s]; omega))

private theorem frame_run : XProg.PolyRun (fun _ => frameKeyP) := by
  intro m hm
  exact ⟨_, _, (by fun_prop : PolynomiallyBounded (fun n => 1000*(m n+1)^2)),
    (by fun_prop : PolynomiallyBounded (fun n => 3*m n+1)), fun n => frame_bound (m n)⟩

private theorem branch_run {p q : ℕ → XProg 105} (i : Fin 105)
    (hp : XProg.PolyRun p) (hq : XProg.PolyRun q) : XProg.PolyRun (fun n => .ifBit i (p n) (q n)) := by
  intro m hm
  obtain ⟨t,l,ht,hl,h⟩ := hp m hm
  obtain ⟨u,k,hu,hk,g⟩ := hq m hm
  exact ⟨_,_,(ht.max hu).add (.const 1),hl.max hk,fun n =>
    xbound_ifBit (EncW.XBound.mono (h n) le_rfl (le_max_left ..))
      (EncW.XBound.mono (g n) le_rfl (le_max_right ..))⟩

private theorem output_le (L : ℕ) : outputBounds L ≤ fun _ => L := by
  intro i; simp only [outputBounds]; split_ifs <;> omega

private theorem rejected_run : XProg.PolyRun (fun n => invalidP (dims n)) := by
  intro x hx
  let m n := budget (dims n) (x n)
  have hm : PolynomiallyBounded m := polynomial_budget hx
  refine ⟨fun n => rejectClock (m n),fun n => m n+m n,?_,hm.add hm,fun n l hl => ?_⟩
  · simp only [rejectClock,entryClock,inputClock,appendAllowance]; key_poly
  · obtain ⟨h,hp,ht,hk,_⟩ := budget_bounds (dims n) (x n)
    have c := reject_cert _ _ (budget_capacity n (x n)) hp ht hk l (fun i => (hl i).trans h)
    exact ⟨c.time,c.len.trans (output_le _)⟩

private theorem guard_run :
    XProg.PolyRun (fun n => .prog (guardP (keyInputBound (dims n) predLen))) := by
  intro x hx
  have hi := polynomial_keyInput
  refine ⟨fun n => leT (keyInputBound (dims n) predLen) (x n),_,?_,hx.add (.const 1),
    fun n => xbound_prog (ubp_guardP _ _)⟩
  unfold leT
  key_poly

private theorem length_seq {k} (p q : XProg k) (l : Fin k → ℕ) :
    XProg.lenBoundT (.seq p q) l = XProg.lenBoundT q (XProg.lenBoundT p l) := rfl

private theorem reassociate {k} {p q r : XProg k} {a b : Fin k → ℕ} {T : ℕ}
    (h : Cert (.seq p (.seq q r)) a b T) : Cert (.seq (.seq p q) r) a b T :=
  ⟨h.len,by simpa only [XProg.timeBoundT_seq,length_seq,Nat.add_assoc] using h.time⟩

private theorem accepted_run
    (ha : Candidate.AttemptBound (fun n => tryKeyC (dims n) (boxBits n) (acceptRadius n))) :
    XProg.PolyRun (fun n => validP (dims n) (boxBits n) (acceptRadius n)) := by
  intro x hx
  let m n := budget (dims n) (x n)
  have hm : PolynomiallyBounded m := polynomial_budget hx
  obtain ⟨t,l,ht,hl,h⟩ := Candidate.polynomial_suffix ha m hm
  refine ⟨fun n => entryClock (m n) + (prepareClock (m n) (dims n).N (dims n).K + t n),l,
    ?_,hl,fun n a ha => ?_⟩
  · have hh := polynomial_prepareClock hm
    unfold entryClock
    key_poly
  · obtain ⟨hx',hp,ht',_,hw⟩ := budget_bounds (dims n) (x n)
    have c := budget_capacity n (x n)
    have e := entry_cert _ _ c a (fun i => (ha i).trans hx')
    have g := layout_inputs (m n) (dims n).N (dims n).K (fun _ => m n) (fun _ => le_rfl) c.ring c.degree c.width
    have p := prepare_cert _ _ rfl c hw hp ht' _ g
    have last := h n _ g
    have core := reassociate (p.seq last)
    have total : Cert (validP (dims n) (boxBits n) (acceptRadius n)) a (outputBounds (l n)) _ := e.seq core
    exact ⟨total.time,total.len.trans (output_le _)⟩

theorem key_cost_of_attempt
    (ha : Candidate.AttemptBound (fun n => tryKeyC (dims n) (boxBits n) (acceptRadius n))) :
    PolynomiallyBounded (fun n => (keyMB (dims n) (boxBits n) (acceptRadius n) predLen).cost) := by
  have program := parse_run.seq ((check_run.seq (branch_run 2 (accepted_run ha) rejected_run)).seq frame_run)
  have clear_run (i : Fin 105) : XProg.PolyRun (fun _ => .prog (clr i)) := XProg.PolyRun.of_stable rfl
  have all := guard_run.seq (branch_run 103 ((clear_run 103).seq program) (clear_run 0))
  let size n := keyInputBound (dims n) predLen + 1
  have hs : PolynomiallyBounded size := polynomial_keyInput.add (.const 1)
  obtain ⟨t,l,ht,hl,h⟩ := all size hs
  have htime : PolynomiallyBounded (fun n => (keyMB (dims n) (boxBits n) (acceptRadius n) predLen).time) := by
    apply PolynomiallyBounded.mono_of_le (g := fun n => (2*size n+2)+t n+(2*l n+2)) (by fun_prop)
    intro n
    exact EncW.XBound.total (h n) 0 0 le_rfl
  obtain ⟨A,a,hA⟩ := polynomiallyBounded_iff_le.mp htime
  obtain ⟨B,b,hB⟩ := polynomiallyBounded_iff_le.mp polynomial_key_states
  obtain ⟨C,hC⟩ := Machine.polyCost_bitLength (M := fun n => keyMB (dims n) (boxBits n) (acceptRadius n) predLen)
    (k := 105) (a := a) (b := b) (fun _ => rfl) ⟨A,hA⟩ ⟨B,hB⟩
  exact polynomiallyBounded_iff_le.mpr ⟨C,_,hC⟩

/-- Including the overlong input path, rejection sampling and the transitions of the actual machine. -/
theorem polynomial_key_cost :
    PolynomiallyBounded (fun n => (keyMB (dims n) (boxBits n) (acceptRadius n) predLen).cost) :=
  key_cost_of_attempt Candidate.honestAttempt

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
/-- Explicit upper degree for the full guarded KeyGen machine. -/
theorem key_cost_degree :
    PolyCost (fun n => (keyMB (dims n) (boxBits n) (acceptRadius n) predLen).cost) 18 := by
  extract_poly_cost polynomial_key_cost

end AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
