import ExpLUT.ProductSchedule
import ExpLUT.ProductRun

/-! Regrouping each actual transform instruction block into the corresponding modular arithmetic on one full tower. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


end MulTail
open Switch (Tower Gives)
open ProductNTT

theorem product_ntt {p : Params} {t : Tower} {s : S} {c : ProductNTT.Spec}
    (shape : c.L = 4 ∨ c.L = 7) (good : t.Good) (hj : p.j < 7)
    (hr : p.ring+16000 ≤ B) (regs : Known p t s (initial c)) :
    Gives s c.first (ProductNTT.code c) (ProductNTT.trace c p t)
      (fun u => c.back → u.regs c.next = some (add (p.atPtr .root) 512)) := by
  obtain ⟨ok,low,_⟩ := product_ntt_schedule shape
  exact product_ntt_chain good hj hr le_rfl regs
    (fun z hz => of_decide_eq_true (List.all_eq_true.mp low z hz)) ok

#print axioms product_ntt
end ExpLUT
