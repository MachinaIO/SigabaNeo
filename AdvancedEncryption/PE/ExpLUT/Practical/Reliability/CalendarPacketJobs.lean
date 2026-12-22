import PE.ExpLUT.Practical.Reliability.CalendarService

/-! One successful initial read serves all scalar jobs, every acceptance filter and every subsequent compaction. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus.Channel
open Call Scalar Scalar.LoopSpec IntegerTable
set_option maxRecDepth 3100
variable {r : ℕ} (h : Channel r) {s : Domain} {base jobs start active : ℕ}

/-- The tile is fetched once, before choosing a lane or a compaction order. -/
theorem load {d : Read} (hg : d.guard (limit r s)) :
    ∃ m, read h.service r ⟨s,h.ids s,d⟩ = .ok m :=
  (h.reads s d hg).imp fun _ v => v.1

theorem matching {α : Type} {u : Except Fault Heap} {m : Heap}
    (hm : u = .ok m) (f : Heap → α) (x : α)
    (hv : ∃ n, u = .ok n ∧ f n = x) : f m = x := by
  obtain ⟨n,hn,hx⟩ := hv
  rw [Except.ok.inj (hm.symm.trans hn),hx]

theorem gaussians {β : Type} (hd : (Region.triple base jobs).Fits (limit r s))
    (hc : 0 < active) (hs : start+active ≤ jobs) :
    let a := ordinary s base 3 jobs
    ∃ m, read h.service r ⟨s,h.ids s,a.area.first start active⟩ = .ok m ∧
      ∀ (i : Fin active) (next : ℕ → ℕ → ℕ) (A : Parameters),
        Lookup.Sized A → A.factors = factors → ∀ accept : ℤ → Option β,
        a.loop h.service h.ids r (start+i.val) (readGaussian A accept) next 128 m i.val 0 =
          some ((Lookup.read A (stage h.view s) (base+(start+i.val)*384) 128).bind accept) := by
  obtain ⟨m,hm,_⟩ := Region.initialize_tile h.reads hd hc hs
  refine ⟨m,hm,fun i next A hA hf accept => ?_⟩
  exact matching hm (fun n => (ordinary s base 3 jobs).loop h.service h.ids r (start+i.val)
    (readGaussian A accept) next 128 n i.val 0) _ (gaussian_loop h.reads hd hc hs i next A hA hf accept)

theorem uniforms {α β : Type} (hd : (Region.unit base jobs).Fits (limit r s))
    (hc : 0 < active) (hs : start+active ≤ jobs) :
    let a := ordinary s base 1 jobs
    ∃ m, read h.service r ⟨s,h.ids s,a.area.first start active⟩ = .ok m ∧
      ∀ (i : Fin active) (next : ℕ → ℕ → ℕ) (f : UInt64 → Option α) (accept : α → Option β),
        a.loop h.service h.ids r (start+i.val) (readOne f accept) next 128 m i.val 0 =
          some (((List.range 128).findSome? fun t =>
            f (Uniform.atWord (stage h.view s) (base+(start+i.val)*128) t)).bind accept) := by
  obtain ⟨m,hm,_⟩ := Region.initialize_tile h.reads hd hc hs
  refine ⟨m,hm,fun i next f accept => ?_⟩
  exact matching hm (fun n => (ordinary s base 1 jobs).loop h.service h.ids r (start+i.val)
    (readOne f accept) next 128 n i.val 0) _ (uniform_loop h.reads hd hc hs i next f accept)

#print axioms uniforms
#print axioms gaussians
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
