import PE.ExpLUT.RunStepHead

/-! Shared bounded reads for the key generation and decryption heads. -/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit
open AdvancedCryptography.PE.BranchingProgram

namespace ShortRead

theorem shape (n : ℕ) : OutShape ReadFrame [n] := by
  intro xs cs
  let x := fit (2*n+1) (port xs 0)
  have hd := FrameRead.decode_length n (natsToBits x) (by rw [length_natsToBits, length_fit])
  change Component.Shaped FrameRead.component [n] FrameRead.component.outputs (FrameRead.component.meaning [n] [x] cs)
  simp only [Component.Shaped, FrameRead.component, pt, port, List.getD_cons_zero, List.zip_cons_cons,
    List.zip_nil_left, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, Size.eval, length_bitsToNats, hd]
  simp [Component.env]
  exact ⟨Bool.toNat_le _, fun _ hx => Nat.le_of_lt_succ (lt_of_mem_bitsToNats hx)⟩

abbrev Word := List Bool
def padded (D : ℕ) (x : Word) := x ++ List.replicate D false

/-- Agreement up to a known bound suffices for all the following fixed reads. -/
def Window (a : Array ℕ) (n : ℕ) (v : Word) : Prop :=
  (natsToBits a.toList).take n = v.take n

theorem initial (D : ℕ) (x : Word) : Window (chunks D 1 x).toArray D (padded D x) := by
  unfold Window padded
  rw [List.toList_toArray, natsToBits_chunks_one, List.take_take, min_self]

theorem slice {α : Type} {u v : List α} {n i k : ℕ} (h : u.take n = v.take n)
    (hb : i + k ≤ n) : (u.drop i).take k = (v.drop i).take k := by
  have e := congrArg (List.take k ∘ List.drop i) h
  simpa only [Function.comp_apply, List.drop_take, List.take_take,
    min_eq_left (show k ≤ n - i by omega)] using e

theorem window_bits {a : Array ℕ} {n i k : ℕ} {v : Word} (h : Window a n v)
    (hb : i + k ≤ n) :
    natsToBits ((a.toList.drop i).take k) = (v.drop i).take k := by
  unfold natsToBits
  rw [List.map_take, List.map_drop]
  exact slice h hb

/-- Success determines the frame uniquely even if the following bits are
another frame or padding, and even if the supplied word is too long. -/
theorem read_exact (w r : Word) (n : ℕ) (hb : 2*n+1 ≤ (frameBits w ++ r).length) :
    (FrameRead.decode ((frameBits w ++ r).take (2*n+1))).1 = true ↔ w.length = n := by
  constructor
  · intro h
    have e := FrameRead.valid_frame _ h
    have hu := unframe?_frameBits_append (FrameRead.decode ((frameBits w ++ r).take (2*n+1))).2 []
    rw [List.append_nil, e] at hu
    have eq := (unframe?_take w r _ hu).1
    rw [eq] at e
    have hl := congrArg List.length e
    simp only [List.length_take, List.length_append, length_frameBits] at hl
    rw [List.length_append, length_frameBits] at hb
    omega
  · intro hw
    rw [List.take_left' (show (frameBits w).length = 2*n+1 by rw [length_frameBits,hw]),
      FrameRead.decode_frame]

theorem unframe_inv : ∀ (v f r : Word), unframe? v = some (f,r) → v = frameBits f ++ r
  | [], _, _, h => by simp [unframe?] at h
  | [true], _, _, h => by simp [unframe?] at h
  | false :: v, _, _, h => by
    simp only [unframe?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | true :: b :: v, _, _, h => by
    simp only [unframe?, Option.map_eq_some_iff] at h
    obtain ⟨⟨f,r⟩,hf,e⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [frameBits_cons, unframe_inv v f r hf]
    rfl

theorem parse_inv (fuel : ℕ) (v : Word) (ws : List Word)
    (h : parseTupleF fuel v = some ws) : v = encodeTuple ws := by
  induction fuel generalizing v ws with
  | zero =>
    cases v <;> simp [parseTupleF] at h
    subst ws
    rfl
  | succ fuel ih =>
    cases v with
    | nil => simp [parseTupleF] at h; subst ws; rfl
    | cons b v =>
      simp only [parseTupleF] at h
      split at h
      · rename_i r hr
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨fs,hfs,rfl⟩ := h
        rw [encodeTuple_cons, unframe_inv _ _ _ hr, ih _ _ hfs]
      · simp at h

/-- A two-field parse has no room for either a truncated frame or a spare bit. -/
theorem table_inv {p w r f : Word} {n M : ℕ}
    (h : field? 2 1 M 0 ((frameBits p ++ (frameBits w ++ r)).take n) = some f) : f = w := by
  unfold field? at h
  split at h
  · rename_i fs he
    simp only [Nat.zero_ne_one, ite_false] at h
    split at h
    · rename_i hs
      have e := parse_inv _ _ _ he
      have len := hs.1
      match fs, len with
      | [a,b], _ =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq] at h
        subst f
        rw [encodeTuple_cons, encodeTuple_cons, encodeTuple_nil, List.append_nil] at e
        have hu := unframe?_frameBits_append a (frameBits b)
        rw [← e] at hu
        have er := (unframe?_take p _ _ hu).2
        have hb := unframe?_frameBits_append b []
        rw [List.append_nil, er] at hb
        exact (unframe?_take w r _ hb).1
    · simp at h
  · simp at h

theorem table_good {p w : Word} (r : Word) {M : ℕ} (hl : p.length + w.length = M) :
    field? 2 1 M 0 ((frameBits p ++ (frameBits w ++ r)).take (2*M+2)) = some w := by
  rw [← List.append_assoc, List.take_left' (show (frameBits p ++ frameBits w).length = 2*M+2 by
    simp only [List.length_append, length_frameBits]; omega)]
  have h := field?_encodeTuple (ws := [p,w]) (n := 2) (j := 1) (M := M) (x := 0)
    rfl (by decide) (by simp; omega)
  simpa only [encodeTuple_cons, encodeTuple_nil, List.append_nil, List.getD_cons_succ,
    List.getD_cons_zero] using h

theorem pad_le (S κ : ℕ) : envG S κ "W" * envG S κ "b" ≤ envG S κ "Lmpk" := by
  have hn : envG S κ "W" ≤ envG S κ "N" := by
    rw [env_W, env_N, env_e]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : envG S κ "b" ≤ envG S κ "K" := by
    rw [envD_b,envD_K]
    exact (Dim.dims S κ).hb
  rw [env_Lmpk, env_RB, env_P]
  exact (Nat.mul_le_mul hn hk).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem given_len (S κ : ℕ) : (given κ).length = envG S κ "Lg" := by
  rw [env_Lg]
  simp only [given, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frameBits,
    List.length_replicate, List.length_nil]
  omega

theorem table_len {S t : ℕ} (hS : 0 < S) (F : LayeredProgram (Symbol w8) S t) :
    envG S (t+1) "W" * envG S (t+1) "b" + (Growing.layerTableWord hS F).length =
      envG S (t+1) "Lt" := by
  have hb : envG S (t+1) "b" = Growing.tableAddress S := by rw [env_b, env_S]; rfl
  rw [Growing.layerTableWord_length, env_Lt, env_W, hb]
  ring

theorem tp_len {S κ : ℕ} {w : Word}
    (h : tpOk (envG S κ "S") (envG S κ "b") κ w ≠ 0) :
    envG S κ "W" * envG S κ "b" + w.length = envG S κ "Lt" := by
  rw [env_S] at h
  by_cases hp : 0 < S
  · cases κ with
    | zero => exact False.elim (h (tpOk_zero _ _ _))
    | succ t =>
      rw [tpOk_succ hp] at h
      have he : Growing.layerTableWord hp (Growing.decodeLayerTable hp t w) = w := by
        by_contra hn
        simp [hn] at h
      exact he ▸ table_len hp (Growing.decodeLayerTable hp t w)
  · simp [tpOk, tableParse, hp] at h

end ShortRead
end AdvancedCryptography.ExpLUT.Arch
