import SigabaNeoStd.Machines.Prog.Exact

/-!
# Relabelled programs on stores that are blank elsewhere

A program written on `n` tapes and placed on `k` tapes by an injective relabelling `u`
(`Prog.map`) takes exactly as long as on its own tapes when every other tape is blank
(`exactTime_map_of_blank`): the longest word is then among the relabelled tapes.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k n : ℕ} {u : Fin n → Fin k}

/-- Every tape outside the image of `u` is blank. -/
def BlankOff (u : Fin n → Fin k) (s : Store k) : Prop := ∀ t, (∀ m, u m ≠ t) → s t = []

theorem maxLen_comp_of_blank (s : Store k) (hs : BlankOff u s) : maxLen (s ∘ u) = maxLen s := by
  apply le_antisymm
  · rw [maxLen_le_iff]; intro i; exact length_le_maxLen s (u i)
  · rw [maxLen_le_iff]; intro t
    by_cases ht : ∃ m, u m = t
    · obtain ⟨m, rfl⟩ := ht; exact length_le_maxLen (s ∘ u) m
    · rw [hs t fun m hm => ht ⟨m, hm⟩]; exact Nat.zero_le _

theorem BlankOff.extend (hu : Function.Injective u) {s : Store k} (hs : BlankOff u s)
    (w : Store n) : BlankOff u (Function.extend u w s) := fun t ht => by
  rw [extend_apply_of_not_mem w s ht]; exact hs t ht

namespace Prog

theorem coinFreeB_map (u : Fin n → Fin k) : ∀ p : Prog n, (map u p).coinFreeB = p.coinFreeB
  | prim _ | coin _ => rfl
  | seq p q | ifBlank _ p q | ifBit _ p q => by
    simp only [map, coinFreeB, coinFreeB_map u p, coinFreeB_map u q]
  | loop _ body => coinFreeB_map u body

theorem BlankOff.run_map (hu : Function.Injective u) (p : Prog n) {s : Store k}
    (hs : BlankOff u s) : BlankOff u (run (map u p) s) := by
  rw [Prog.run_map hu]; exact hs.extend hu _

theorem roundStep_map_iter (hu : Function.Injective u) (i : Fin n) (body : Prog n) (s : Store k) :
    ∀ j, (roundStep (u i) (map u body))^[j] s =
      Function.extend u ((roundStep i body)^[j] (s ∘ u)) s
  | 0 => (extend_comp_self s).symm
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', roundStep_map_iter hu i body s j,
      roundStep, roundStep]
    have ht : tailAt (u i) (Function.extend u ((roundStep i body)^[j] (s ∘ u)) s) =
        Function.extend u (tailAt i ((roundStep i body)^[j] (s ∘ u))) s := by
      rw [tailAt, tailAt, extend_update hu, hu.extend_apply]
    rw [ht, Prog.run_map hu, extend_comp_of_inj hu, extend_extend hu]

/-- **A relabelled program on a store that is blank elsewhere takes the time of the program on
its own tapes.** -/
theorem exactTime_map_of_blank (hu : Function.Injective u) :
    ∀ (p : Prog n) (s : Store k), BlankOff u s → exactTime (map u p) s = exactTime p (s ∘ u)
  | prim p, s, hs => by
    simp only [map, exactTime, Prim.pad_map, maxLen_comp_of_blank s hs]
  | coin i, s, hs => by
    simp only [map, exactTime, maxLen_comp_of_blank s hs]
  | seq p q, s, hs => by
    have h1 := exactTime_map_of_blank hu p s hs
    have h2 := exactTime_map_of_blank hu q (run (map u p) s) (BlankOff.run_map hu p hs)
    rw [Prog.run_map hu, extend_comp_of_inj hu] at h2
    simp only [map, exactTime, h1]
    rw [Prog.run_map hu, ← h2]
  | ifBlank i p q, s, hs => by
    simp only [map, exactTime, exactTime_map_of_blank hu p s hs,
      exactTime_map_of_blank hu q s hs, Function.comp_apply]
  | ifBit i p q, s, hs => by
    simp only [map, exactTime, exactTime_map_of_blank hu p s hs,
      exactTime_map_of_blank hu q s hs, Function.comp_apply]
  | loop i body, s, hs => by
    rw [map, exactTime_loop, exactTime_loop]
    simp only [Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [roundStep_map_iter hu i body s j]
    set w := (roundStep i body)^[j] (s ∘ u)
    have hb : BlankOff u (Function.extend u w s) := hs.extend hu w
    have hb' : BlankOff u (tailAt (u i) (Function.extend u w s)) := by
      intro t ht
      rw [tailAt, Function.update_of_ne (fun h => ht i h.symm)]
      exact hb t ht
    have e1 : maxLen (Function.extend u w s) = maxLen w := by
      rw [← maxLen_comp_of_blank _ hb, extend_comp_of_inj hu]
    have e2 : tailAt (u i) (Function.extend u w s) ∘ u = tailAt i w := by
      rw [tailAt, tailAt, ← extend_update hu, hu.extend_apply, extend_comp_of_inj hu]
    rw [e1, exactTime_map_of_blank hu body _ hb', e2]

end Prog

end SigabaNeo.Tape
