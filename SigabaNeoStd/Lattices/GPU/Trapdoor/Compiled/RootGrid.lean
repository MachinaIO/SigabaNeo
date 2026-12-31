import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootScale

/-!
# All schedules of the compiled CUDA root table generator
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

variable {key : Buffer} {heap : List Alloc} {t : Id} {z : Thread} {r : ℕ}

theorem finish (fit : key.Fits heap 65600) (admit : (launch key.addr heap).Admits roots_kernel)
    (hr : r = mid (aux t) - 1 ∨ r = mid (aux t) ∨ r = mid (aux t) + 1)
    (h : Abs z 421 ((315,testIndex t)::rejoin key.addr t r)) :
    let P := machine key.addr heap
    Choice.Path P t Sum.argsOnly P.init (image key) (Maximum.halt P t) z
      (fun l => index t = 0 ∧ (scaleField key t l ∨ scaleShoupField key t l)) := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  have exit : ∀ {s : Thread} {ρ : SymRegs}, Abs s 736 ρ →
      Choice.Path P t Sum.argsOnly P.init (image key) (Maximum.halt P t) s blank := by
    intro s ρ hs
    have he : (P.env t).code[s.pc]? = some (none,.exit) := by rw [hc,hs.2.1]; rfl
    exact .plain (Lane.exit hs.1 he) ⟨rfl,hs.1⟩
  by_cases hi : index t = 0
  · obtain ⟨a,l,ha⟩ := scaleBegin fit admit hi h
    obtain ⟨b,k,hb⟩ := lastStore fit admit hi hr ha
    simpa only [hi,true_and,blank,or_false] using
      Choice.Path.segment l (.segment k (exit hb))
  · obtain ⟨_,l,hy⟩ := taken (p := 315) (dest := 736) (v := testIndex t)
      (R := Sum.argsOnly) (M := P.init) (N := image key) h hc rfl rfl
      (by simp [testIndex,hi])
    simp only [hi,false_and]
    exact Choice.Path.before l (exit hy)

theorem path (fit : key.Fits heap 65600) (admit : (launch key.addr heap).Admits roots_kernel)
    (t : Id) :
    let P := machine key.addr heap
    Choice.Path P t Sum.argsOnly P.init (image key) (Maximum.halt P t) (P.env t).start
      (writes key t) := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  obtain ⟨_,l,ha⟩ := header_run t (room fit admit) (power_store fit admit t)
  refine .segment l (reciprocal (d := 87) (i := 86) (aux t) ha hc rfl rfl ?_)
  intro r hr s hs
  obtain ⟨_,k,hb⟩ := tableQuotient fit admit hr hs
  exact .segment k (finish fit admit hr hb)

theorem execute (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) :
    Maximum.Executes (machine key.addr heap) (fun l => ∃ t, writes key t l)
      (fun y => ∀ t l, writes key t l → y.mem l = image key l) := by
  refine Choice.lanes (C := roots_kernel.body) (reads := fun _ => Sum.argsOnly)
    (fun _ => rfl) (by decide +kernel) (conflicts key) ?_
  intro t
  exact Choice.Path.run (path fit admit t) (fun _ => writes_heap)

/-- A single launch supplies both directions for both primes. The same table
contents are obtained under every schedule and every admitted rounding of
the reciprocal seed. No other bytes of the key are changed. -/
theorem tables (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) :
    ∃ d, decodeEntry rootsArt = some d ∧
      Maximum.Executes ((launch key.addr heap).prog d) (fun l => ∃ t, writes key t l)
        (fun y => ∀ a f b, placed key a f b → Ntt.Roots b f (selected a) y.mem) := by
  exact ⟨_,roots_ptx_decoded,(execute fit admit).map fun _ h => ready h⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
