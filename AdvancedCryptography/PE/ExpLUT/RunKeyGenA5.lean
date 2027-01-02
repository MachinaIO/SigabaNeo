import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.RunKeyGenA4

/-!
# Part A of `keyGen`: the table coefficients and the copies

`LutCoefs` on the lookup tables and modes of `F` gives the coefficients `F.coefs i` (`Y_lut`);
copies between buffers of ring elements (`copy_patch`, `copy_full`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Encode
open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem getD_tabL (S κ : ℕ) (F : BP (Pos κ)) {i u : ℕ} (hi : i < κ) (hu : u < 2 ^ (dims S κ).b) :
    (tabL S κ F).getD (i * 2 ^ (dims S κ).b + u) 0 = F.table i u := by
  unfold tabL
  rw [getD_flatMap_uniform _ (n := 2 ^ (dims S κ).b) (fun _ => by simp) 0 (by simpa using hi) hu]
  simp [List.getD_eq_getElem?_getD, hu]

theorem getD_modeL {κ i : ℕ} (hi : i < κ) : (modeL κ).getD i 0 = if i + 1 < κ then 0 else 1 := by
  simp [modeL, List.getD_eq_getElem?_getD, hi]

theorem headD_take_drop (l : List ℕ) (i : ℕ) : ((l.drop i).take 1).headD 0 = l.getD i 0 := by
  rcases h : l.drop i with _ | ⟨a, t⟩
  · have : l.length ≤ i := by simpa using h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
  · have : (l.drop i).getD 0 0 = l.getD (i + 0) 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [h] at this
    simpa using this

theorem getD_take_drop (l : List ℕ) {c j : ℕ} (o : ℕ) (h : j < c) :
    ((l.drop o).take c).getD j 0 = l.getD (o + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem lutc_congr {N K b : ℕ} {c c' : ℕ → RR N K} (h : ∀ u < 2 ^ b, c u = c' u) (j : ℕ) :
    lutc N K b c j = lutc N K b c' j := by
  unfold lutc
  congr 1
  exact Finset.sum_congr rfl fun u hu => by rw [h u (Finset.mem_range.mp hu)]

/-- **`LutCoefs⟨N, K, b, b⟩`** on the table and the mode of step `i`: the coefficients
`F.coefs i`. -/
theorem Y_lut {D : Dims} {κ : ℕ} {env : String → ℕ} (he : EnvA D κ env) (s : Store) {x y : Ref}
    (F : BP (Pos κ)) (hT : F.T = κ) {i : ℕ} (hi : i < κ) {L : List ℕ}
    (hL : ∀ u < 2 ^ D.b, L.getD (i * 2 ^ D.b + u) 0 = F.table i u)
    (hx : s.lookup x.buf = some L.toArray)
    (hxi : x.idx.eval κ env = i * 2 ^ D.b)
    (hy : s.lookup y.buf = some (modeL κ).toArray) (hyi : y.idx.eval κ env = i) (cs : List Bool) :
    LutCoefs.meaning ((["N", "K", "b", "b"] : List Size).map (·.eval κ env))
      ((LutCoefs.inputs.zip [x, y]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (LutCoefs.env ((["N", "K", "b", "b"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K (2 ^ D.b) (F.coefs (setting D) i)] := by
  have hps : (["N", "K", "b", "b"] : List Size).map (·.eval κ env) = [D.N, D.K, D.b, D.b] := by
    simp only [List.map_cons, List.map_nil, Size.eval, he.N, he.K, he.b]
  rw [hps, reads_LutCoefs]
  change [rlist D.N D.K (2 ^ D.b) fun j =>
      if (rdRef κ s env y 1).headD 0 = 0 then
        lutc D.N D.K D.b (fun u => monoX D.N ^ (rdRef κ s env x (2 ^ D.b)).getD u 0) j
      else lutc D.N D.K D.b (fun u => (((rdRef κ s env x (2 ^ D.b)).getD u 0 : ℕ) : RR D.N D.K)) j] = _
  have hm : (rdRef κ s env y 1).headD 0 = if i + 1 < κ then 0 else 1 := by
    rw [rdRef, hy, hyi, Option.getD_some, List.toList_toArray, headD_take_drop, getD_modeL hi]
  have hL' : ∀ u < 2 ^ D.b, (rdRef κ s env x (2 ^ D.b)).getD u 0 = F.table i u := by
    intro u hu
    rw [rdRef, hx, hxi, Option.getD_some, List.toList_toArray, getD_take_drop _ _ hu, hL u hu]
  rw [hm]
  refine congrArg (fun l => [l]) (rlist_congr fun j _ => ?_)
  rw [coefs_eq, hT]
  by_cases h1 : i + 1 < κ
  · rw [if_pos h1, if_pos rfl, if_pos h1]
    exact lutc_congr (fun u hu => by rw [hL' u hu]; rfl) j
  · rw [if_neg h1, if_neg (by decide), if_neg h1]
    exact lutc_congr (fun u hu => by rw [hL' u hu]) j

/-! ### Copies -/

section Copies

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- A copy into a part of a buffer of ring elements. -/
theorem copy_patch {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) {N K n1 n2 o1 o2 k : ℕ}
    {f1 f2 : ℕ → RR N K} (h1 : HasR N K s src.buf n1 f1) (hi1 : src.idx.eval κ env = o1 * N)
    (h2 : HasR N K s d.buf n2 f2) (hi2 : d.idx.eval κ env = o2 * N) (hk : c.eval κ env = k * N)
    (hk1 : o1 + k ≤ n1) (hk2 : o2 + k ≤ n2) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      HasR N K s' d.buf n2 (upd f2 o2 k fun q => f1 (o1 + q)))
      (Node.run impl κ H (.copy d src c) env s) := by
  refine good_mono NF ?_ (copy_vals impl κ H NF hc hsafe hs)
  rintro s' ⟨hs', hk', hw⟩
  refine ⟨hs', hk', hasR_wr h2 (fun a ha => ?_) hk2⟩
  rw [hw a ha, hi2, hk, rdRef_hasR h1 hi1 hk1]

include hc in
/-- A copy into a whole buffer of ring elements. -/
theorem copy_full {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) {N K n1 o1 k : ℕ}
    {f1 : ℕ → RR N K} (h1 : HasR N K s src.buf n1 f1) (hi1 : src.idx.eval κ env = o1 * N)
    (hsz : ∃ a, s.lookup d.buf = some a ∧ a.size = k * N) (hi2 : d.idx.eval κ env = 0)
    (hk : c.eval κ env = k * N) (hk1 : o1 + k ≤ n1) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      HasR N K s' d.buf k fun q => f1 (o1 + q))
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨a, ha, hz⟩ := hsz
  refine good_mono NF ?_ (copy_vals impl κ H NF hc hsafe hs)
  rintro s' ⟨hs', hk', hw⟩
  refine ⟨hs', hk', hasR_full ha hz fun a' ha' => ?_⟩
  rw [hw a' ha', hi2, hk, rdRef_hasR h1 hi1 hk1]

end Copies

end AdvancedCryptography.ExpLUT.Arch.KGA
