import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.ComponentMachine.Prog
import SigabaNeoStd.Machines.Prog.Det
import SigabaNeoStd.Machines.Prog.ExactOblivious

/-!
# Relabelled programs: charged time, word bounds and obliviousness

A block written over `n` tapes is embedded into a program over `k` tapes with `Prog.map u` along
an injective relabelling `u`. This file transports the facts used for running times:

* `cnt_map`: the charged time `cnt M` of the relabelled program is that of the block on the
  relabelled store;
* `maxLe_map`: the word bound `MaxLe M` holds if it holds for the block and the tapes outside the
  image of `u` are at most `M` long;
* `coinFree_map`, `obl_map`: coin-freeness and length-obliviousness survive relabelling.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {n k : ℕ} {u : Fin n → Fin k}

theorem tailAt_extend (hu : Function.Injective u) (i : Fin n) (v : Store n) (s : Store k) :
    tailAt (u i) (Function.extend u v s) = Function.extend u (tailAt i v) s := by
  rw [tailAt, tailAt, extend_update hu, hu.extend_apply]

theorem extend_comp_apply (hu : Function.Injective u) (v : Store n) (s : Store k) (i : Fin n) :
    Function.extend u v s (u i) = v i := hu.extend_apply v s i

theorem roundStep_map_iter (hu : Function.Injective u) (i : Fin n) (body : Prog n) (s : Store k) :
    ∀ (j : ℕ) (v : Store n),
      (roundStep (u i) (map u body))^[j] (Function.extend u v s) =
        Function.extend u ((roundStep i body)^[j] v) s
  | 0, v => rfl
  | j + 1, v => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← roundStep_map_iter hu i body s j]
    congr 1
    rw [roundStep, roundStep, tailAt_extend hu, run_map hu, extend_comp_of_inj hu,
      extend_extend hu]

/-- **Charged time of a relabelled program.** -/
theorem cnt_map (hu : Function.Injective u) (M : ℕ) :
    ∀ (p : Prog n) (s : Store k), cnt M (map u p) s = cnt M p (s ∘ u)
  | .prim p, s => by simp only [map, cnt, Prim.pad_map]
  | .coin _, s => rfl
  | .seq p q, s => by
    simp only [map, cnt, cnt_map hu M p, cnt_map hu M q, run_map hu, extend_comp_of_inj hu]
  | .ifBlank i p q, s => by
    simp only [map, cnt, cnt_map hu M p, cnt_map hu M q]; rfl
  | .ifBit i p q, s => by
    simp only [map, cnt, cnt_map hu M p, cnt_map hu M q]; rfl
  | .loop i body, s => by
    simp only [map, cnt]
    show _ = 1 + if (s ∘ u) i = [] then 1 else _
    have hs : s = Function.extend u (s ∘ u) s := (extend_comp_self s).symm
    have e : ∀ j, cnt M (map u body) (tailAt (u i) ((roundStep (u i) (map u body))^[j] s)) =
        cnt M body (tailAt i ((roundStep i body)^[j] (s ∘ u))) := by
      intro j
      conv_lhs => rw [hs]
      rw [roundStep_map_iter hu i body s j, tailAt_extend hu, cnt_map hu M body,
        extend_comp_of_inj hu]
    simp only [e]
    rfl

theorem run_map_apply_of_not_mem (hu : Function.Injective u) (p : Prog n) (s : Store k) {t : Fin k}
    (ht : ∀ m, u m ≠ t) : run (map u p) s t = s t := by
  rw [run_map hu]; exact extend_apply_of_not_mem _ _ ht

theorem maxLen_extend_le (hu : Function.Injective u) {M : ℕ} (v : Store n) (s : Store k)
    (hv : maxLen v ≤ M) (hs : ∀ t, (∀ m, u m ≠ t) → (s t).length ≤ M) :
    maxLen (Function.extend u v s) ≤ M := by
  rw [maxLen_le_iff]
  intro t
  by_cases ht : ∃ m, u m = t
  · obtain ⟨m, rfl⟩ := ht
    rw [hu.extend_apply]; exact (length_le_maxLen v m).trans hv
  · rw [Function.extend_apply' _ _ _ ht]
    exact hs t fun m hm => ht ⟨m, hm⟩

/-- **Word bounds of a relabelled program.** -/
theorem maxLe_map (hu : Function.Injective u) (M : ℕ) :
    ∀ (p : Prog n) (s : Store k), (∀ t, (∀ m, u m ≠ t) → (s t).length ≤ M) →
      MaxLe M p (s ∘ u) → MaxLe M (map u p) s
  | .prim p, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    rw [← extend_comp_self (u := u) s]; exact maxLen_extend_le hu _ _ h hs
  | .coin _, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    rw [← extend_comp_self (u := u) s]; exact maxLen_extend_le hu _ _ h hs
  | .seq p q, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    refine ⟨maxLe_map hu M p s hs h.1, maxLe_map hu M q _ ?_ ?_⟩
    · intro t ht; rw [run_map_apply_of_not_mem hu p s ht]; exact hs t ht
    · rw [run_map hu, extend_comp_of_inj hu]; exact h.2
  | .ifBlank i p q, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    show if (s ∘ u) i = [] then _ else _
    split_ifs at h ⊢
    · exact maxLe_map hu M p s hs h
    · exact maxLe_map hu M q s hs h
  | .ifBit i p q, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    show if hd ((s ∘ u) i) = true then _ else _
    split_ifs at h ⊢
    · exact maxLe_map hu M p s hs h
    · exact maxLe_map hu M q s hs h
  | .loop i body, s, hs, h => by
    simp only [map, MaxLe] at h ⊢
    intro j hj
    have hs' : s = Function.extend u (s ∘ u) s := (extend_comp_self s).symm
    obtain ⟨h1, h2⟩ := h j hj
    rw [hs', roundStep_map_iter hu i body s j]
    refine ⟨maxLen_extend_le hu _ _ h1 hs, ?_⟩
    rw [tailAt_extend hu]
    refine maxLe_map hu M body _ ?_ ?_
    · intro t ht; rw [extend_apply_of_not_mem _ _ ht]; exact hs t ht
    · rw [extend_comp_of_inj hu]; exact h2

theorem coinFreeB_map (u : Fin n → Fin k) : ∀ p : Prog n, (map u p).coinFreeB = p.coinFreeB
  | .prim _ | .coin _ => rfl
  | .seq p q | .ifBlank _ p q | .ifBit _ p q => by
    simp only [map, coinFreeB, coinFreeB_map u p, coinFreeB_map u q]
  | .loop _ body => by simp only [map, coinFreeB, coinFreeB_map u body]

theorem coinFree_map (u : Fin n → Fin k) {p : Prog n} (hp : p.CoinFree) : (map u p).CoinFree := by
  rw [CoinFree, coinFreeB_map]; exact hp

theorem Prim.skel_map (u : Fin n → Fin k) (p : Prim n) : (p.map u).skel = p.skel.map u := by
  cases p <;> rfl

theorem skel_map (u : Fin n → Fin k) : ∀ p : Prog n, (map u p).skel = map u p.skel
  | .prim p => by simp only [map, skel, Prim.skel_map]
  | .coin _ => rfl
  | .seq p q | .ifBlank _ p q | .ifBit _ p q => by simp only [map, skel, skel_map u p, skel_map u q]
  | .loop _ body => by simp only [map, skel, skel_map u body]

theorem obl_map (u : Fin n → Fin k) {p : Prog n} (hp : p.Obl) : (map u p).Obl := by
  induction hp with
  | prim p => exact .prim _
  | coin i => exact .coin _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifBlank i _ _ ih₁ ih₂ => exact .ifBlank _ ih₁ ih₂
  | ifBit i _ _ h ih₁ ih₂ => exact .ifBit _ ih₁ ih₂ (by rw [skel_map, skel_map, h])
  | loop i _ ih => exact .loop _ ih

theorem agree_extend {P : Finset (Fin k)} {s s' : Store k} (h : Agree P s s') (w : Store n) :
    Agree P (Function.extend u w s) (Function.extend u w s') := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · by_cases hx : ∃ m, u m = t
    · simp only [Function.extend_def, hx, ↓reduceDIte]
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]; exact h.1 t
  · by_cases hx : ∃ m, u m = t
    · simp only [Function.extend_def, hx, ↓reduceDIte]
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]; exact h.2 t ht

/-- **A relabelled program touching only public tapes** is oblivious with respect to them. -/
theorem obp_map_sub (hu : Function.Injective u) {P : Finset (Fin k)} (hP : ∀ m, u m ∈ P) :
    ∀ p : Prog n, p.CoinFree → ObP P (map u p)
  | .prim p, _ => .prim _ fun s s' hs => by
    have e : s ∘ u = s' ∘ u := funext fun m => hs.2 _ (hP m)
    simp only [Prim.apply_map hu, e]
    exact agree_extend hs _
  | .coin _, h => absurd h (by simp [CoinFree, coinFreeB])
  | .seq p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .seq (obp_map_sub hu hP p h.1) (obp_map_sub hu hP q h.2)
  | .ifBlank i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBlank _ (obp_map_sub hu hP p h.1) (obp_map_sub hu hP q h.2)
  | .ifBit i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBitP _ (hP i) (obp_map_sub hu hP p h.1) (obp_map_sub hu hP q h.2)
  | .loop i body, h => .loop _ (obp_map_sub hu hP body h)

end SigabaNeo.ComponentMachines.ExpLUTParse
