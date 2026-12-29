import PE.ExpLUT.ReductionComponent
import PE.ExpLUT.RunBits

/-! # Output counts and bit widths of the reduction Components -/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Dim Arch
open AdvancedCryptography.PE.BranchingProgram

private theorem bitFits (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

theorem DecodeAttr.shaped : DecodeAttr.OutputsShaped := by
  intro ps xs hx _ _
  match ps, hx.1 with
  | [k, L, W], _ =>
    have byte (bs : List Bool) (i : ℕ) : ofBits (blk bs i 8) < 256 :=
      (ofBits_lt _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
    simp [Component.Shaped, DecodeAttr, Component.env, pt, par, Size.eval, bytesOf,
      bitFits, byte]

theorem BPRun.shaped : BPRun.OutputsShaped := by
  intro ps xs hx _ _
  match ps, hx.1 with
  | [S, b, T, k], _ =>
    have st (tab xb : List ℕ) (i : ℕ) : bpStates S b tab xb i < 2 ^ b := by
      cases i with
      | zero => exact Nat.two_pow_pos _
      | succ _ => exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have addr (x : ℕ) : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp [Component.Shaped, BPRun, Component.env, pt, par, Size.eval, List.lookup, bitFits, st, addr]

theorem length_flatMap_const {α : Type} (l : List α) (g : α → List ℕ) (L : ℕ)
    (h : ∀ x, (g x).length = L) : (l.flatMap g).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, h]; ring

theorem lt_flatMap {α : Type} (l : List α) (g : α → List ℕ) (B : ℕ)
    (h : ∀ x, ∀ y ∈ g x, y < B) : ∀ y ∈ l.flatMap g, y < B := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨c, -, hc⟩ := hy
  exact h c y hc

theorem lt_flatMap_coefs {α : Type} (D : Dims) (l : List α) (g : α → Rg D) :
    ∀ y ∈ l.flatMap (fun c => coefsOf D (g c)), y < 2 ^ D.K := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨c, -, hc⟩ := hy
  exact coefsOf_lt D _ y hc

private theorem instCoefs_shaped (S k Nx W : ℕ) (D : Dims)
    (x : CircInst (setting D) (Wb D) (Jh D)) :
    ParseInst.Shaped [S, k, Nx, W, (D.mb + D.K) * D.N, 2 * D.b * (2 * D.K) * D.N, D.N, D.K]
      ParseInst.outputs (instCoefs D x) := by
  have hb (g : BCol (Wb D) (setting D).τ → Rg D) :
      ((bcols D).flatMap fun c => coefsOf D (g c)).length = (D.mb + D.K) * D.N := by
    rw [length_flatMap_const _ _ D.N (fun _ => length_coefsOf _ _), length_bcolsOf, setting_τ]
  have hh (g : Jh D → Col (setting D).τ → Rg D) :
      ((jhs D).flatMap fun j => (cols (setting D).τ).flatMap fun c =>
        coefsOf D (g j c)).length = 2 * D.b * (2 * D.K) * D.N := by
    rw [length_flatMap_const _ _ (2 * D.K * D.N) (fun j => by
      rw [length_flatMap_const _ _ D.N (fun _ => length_coefsOf _ _), length_cols, setting_τ]),
      length_jhs, Nat.mul_assoc]
    ring
  refine ⟨rfl, ?_⟩
  intro p hp
  simp only [instCoefs, ParseInst, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hb x.aB, lt_flatMap_coefs D _ x.aB⟩
  · exact ⟨hb x.vB, lt_flatMap_coefs D _ x.vB⟩
  · exact ⟨length_coefsOf D x.ad, coefsOf_lt D x.ad⟩
  · exact ⟨length_coefsOf D x.vd, coefsOf_lt D x.vd⟩
  · exact ⟨hh x.aH, lt_flatMap _ _ _ fun j => lt_flatMap_coefs D _ (x.aH j)⟩
  · exact ⟨hh x.vH, lt_flatMap _ _ _ fun j => lt_flatMap_coefs D _ (x.vH j)⟩

private theorem parse_meaning (ps : List ℕ) (xs : List (List ℕ)) (cs : List Bool) :
    ParseInst.meaning ps xs cs =
      (fun D => instCoefs D (Bridge.decode D (qword (par ps 2) (port xs 0) (elem xs 1))))
        (dims (par ps 0) (par ps 1)) := rfl

theorem ParseInst.shaped : ParseInst.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx with
  | [S, k, Nx, W, nb, nh, N, K], ⟨_, _, req⟩ =>
    let D := dims S k
    let pv := [S, k, Nx, W, nb, nh, N, K]
    have he : ParseInst.meaning pv xs cs =
        instCoefs D (Bridge.decode D (qword (par pv 2) (port xs 0) (elem xs 1))) :=
      (parse_meaning pv xs cs).trans (congrArg
        (fun d => instCoefs d (Bridge.decode d (qword (par pv 2) (port xs 0) (elem xs 1))))
        (show dims (par pv 0) (par pv 1) = D by rfl))
    rw [he]
    have h : nb = (D.mb + D.K) * D.N ∧ nh = 2 * D.b * (2 * D.K) * D.N ∧
        N = D.N ∧ K = D.K := of_decide_eq_true req
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact instCoefs_shaped S k Nx W D _

end AdvancedCryptography.ExpLUT.Red
