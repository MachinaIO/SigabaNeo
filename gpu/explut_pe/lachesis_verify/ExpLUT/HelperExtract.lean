import ExpLUT.HelperAdd

/-! Reading, centering, rounding, and publishing the selected modulus
registers for a complete coefficient, including negative digits. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


end Helper
open Helper

theorem helper_extract {s : S} {e : E} {tail tr cut} {p : Lane} {k i d x pc : Nat} {last : Bool}
    (ok : p.Ready) (hk : k < 6*p.L) (hi : i < 16) (big : countReg p.L < d) (hx : x < d)
    (setup : p.Setup k s) (value : s.regs x = some (ofInt 64 (p.input k i)))
    (jump : e.code.drop pc = Helper.emit p.L d pc last ++ tail)
    (cont : ∀ t : S, (∀ r < d, t.regs r = s.regs r) → p.Parts k i d last t →
      (p.L = 7 → last = true → t.regs (d+57) = some 0) → Cert e cut t tail tr) :
    Cert e cut s (Helper.rounding d x (countReg p.L) pc ++ (Helper.emit p.L d pc last ++ tail))
      (p.moduli k i ++ tr) := by
  have b : 16 < d := by unfold countReg at big; split at big <;> omega
  have ring : ringReg p.L < d := by unfold ringReg; split <;> omega
  refine helper_round (helper_small ok hk hi) hx big (helper_sizes ok hk).2.2.2.1 jump value
    setup.2.2.2.2.1 ?_
  intro u low sign word
  have room := ok.ring
  refine helper_emit (q := p.q) (z := p.bal k i) ok.shape jump b (by omega)
    ((low _ ring).trans setup.1) sign ?_
  intro t read
  refine cont t (fun r hr => (read.1 r (by omega)).trans (low r hr)) ?_ read.2.2
  exact ⟨(read.1 _ (by omega)).trans word,read.2.1⟩

theorem helper_start {s : S} {e : E} {tail tr cut} {p : Lane} {k i : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (hi : i < 15) (setup : p.Setup k s)
    (jump : e.code.drop (atEmit p.L i) = Helper.emit p.L (roundReg p.L i) (atEmit p.L i) false ++ tail)
    (cont : ∀ t : S, (∀ r < roundReg p.L i-4, t.regs r = s.regs r) →
      p.Parts k i (roundReg p.L i) false t → Cert e cut t tail tr) :
    Cert e cut s (startCol p.L i ++ tail) (p.coeffAt k i ++ tr) := by
  let d := roundReg p.L i
  have big : countReg p.L+5 < d := by
    unfold d countReg roundReg; split <;> omega
  simp only [startCol,List.append_assoc,List.cons_append,List.nil_append,Lane.coeffAt]
  apply Cert.skip
  · exact setup.2.2.2.2.2
  refine helper_center (s := s.adv) ok hk (by omega) (by omega) setup ?_
  intro u low val
  have saved : p.Setup k u := by
    have ring : ringReg p.L ≤ countReg p.L := by unfold ringReg countReg; split <;> omega
    simp (disch := omega) only [Lane.Setup,low]
    exact setup
  rw [show roundReg p.L i - 4 + 3 = roundReg p.L i - 1 by omega] at val
  refine helper_extract ok hk (by omega) (by omega) (by omega) saved val jump ?_
  intro t keep parts _
  exact cont _ (fun r hr => (keep r (by omega)).trans (low r hr)) parts

#print axioms helper_extract
#print axioms helper_start
end ExpLUT
