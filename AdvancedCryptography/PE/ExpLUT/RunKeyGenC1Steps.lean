import PE.ExpLUT.RunKeyGenC1Math

/-!
# Steps of `keyMidC1` on buffers of ring elements

* `call_hasR`, `call_full`, `copy_hasR`: a call or a copy writing ring elements;
* `safe_C1`: `keyMidC1` is safe;
* the sizes of `keyMidC1` in terms of the dimensions.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-- The buffers `keyMidC1` writes. -/
def wl : List String := ["sB", "yk", "ck", "r1", "gk", "tg", "zk"]

/-- The buffers outside `wl` are those of `s0`. -/
def Fr (s0 s : Store) : Prop := ∀ b, b ∉ wl → s.lookup b = s0.lookup b

theorem fr_step {s0 s s' : Store} {o : String} (ho : o ∈ wl) (h : Fr s0 s)
    (h' : ∀ c, c ≠ o → s'.lookup c = s.lookup c) : Fr s0 s' :=
  fun b hb => (h' b (fun e => hb (e ▸ ho))).trans (h b hb)

theorem hasR_fr {N K : ℕ} {s0 s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K} (h : Fr s0 s)
    (hb : b ∉ wl) (h0 : HasR N K s0 b n f) : HasR N K s b n f := (h b hb).trans h0

theorem hasR_frame {N K : ℕ} {s s' : Store} {b o : String} {n : ℕ} {f : ℕ → RR N K}
    (h' : ∀ c, c ≠ o → s'.lookup c = s.lookup c) (hb : b ≠ o) (h0 : HasR N K s b n f) :
    HasR N K s' b n f := (h' b hb).trans h0

section Gen

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A call writing ring elements** at a ring boundary. -/
theorem call_hasR {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o mm : ℕ} {f g : ℕ → RR N K} (hb : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hom : o + mm ≤ n)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (patch f o mm g)) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  good_mono NF (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hasR_wr hb (fun a ha => by rw [← hidx]; exact h3 a ha) hom⟩)
    (call1_vals impl κ H NF hc hsafe hs hY)

include hc in
/-- **A call writing a whole buffer** of ring elements. -/
theorem call_full {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K mm : ℕ} {g : ℕ → RR N K} {a : Array ℕ} (ha : s.lookup out.buf = some a)
    (hz : a.size = mm * N) (hidx : out.idx.eval κ env = 0)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf mm g) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  good_mono NF (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hasR_full ha hz (fun a' ha' => by
      rw [← hidx]; exact h3 a' ha')⟩)
    (call1_vals impl κ H NF hc hsafe hs hY)

include hc in
/-- **A copy of ring elements** at ring boundaries. -/
theorem copy_hasR {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s)
    {N K n o mm n' o' : ℕ} {f g : ℕ → RR N K} (hd : HasR N K s d.buf n f)
    (hsrc : HasR N K s src.buf n' g) (hdi : d.idx.eval κ env = o * N)
    (hsi : src.idx.eval κ env = o' * N) (hce : c.eval κ env = mm * N) (hom : o + mm ≤ n)
    (hom' : o' + mm ≤ n') :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      HasR N K s' d.buf n (patch f o mm fun q => g (o' + q))) (Node.run impl κ H (.copy d src c) env s) :=
  good_mono NF (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hasR_wr hd (fun a ha => by
      rw [← hdi, ← rdRef_hasR hsrc hsi hom', ← hce]; exact h3 a ha) hom⟩)
    (copy_vals impl κ H NF hc hsafe hs)

include hc in
/-- `call_hasR` with the parameters evaluated. -/
theorem call_hasR' {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o mm : ℕ} {f g : ℕ → RR N K} (hb : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hom : o + mm ≤ n) (pv : List ℕ)
    (hpv : ps.map (·.eval κ env) = pv)
    (hY : ∀ cs, op.component.meaning pv
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env pv))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (patch f o mm g)) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  call_hasR impl κ H NF hc hsafe hs hb hidx hom (by rw [hpv]; exact hY)

include hc in
/-- `call_full` with the parameters evaluated. -/
theorem call_full' {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K mm : ℕ} {g : ℕ → RR N K} {a : Array ℕ} (ha : s.lookup out.buf = some a)
    (hz : a.size = mm * N) (hidx : out.idx.eval κ env = 0) (pv : List ℕ)
    (hpv : ps.map (·.eval κ env) = pv)
    (hY : ∀ cs, op.component.meaning pv
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env pv))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf mm g) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  call_full impl κ H NF hc hsafe hs ha hz hidx (by rw [hpv]; exact hY)

/-- The lookup of a buffer of a fitting store. -/
theorem fits_lookup {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) {nm : String} {b : Buffer}
    (hb : impl.buffer? nm = some b) : ∃ a, s.lookup nm = some a ∧ a.size = b.length.eval κ env := by
  obtain ⟨a, h1, h2, -⟩ := hs nm b hb
  exact ⟨a, h1, h2⟩

end Gen

/-! ### Safety -/

theorem safeAll_append {impl : Implementation} {κ : ℕ} {env : String → ℕ} :
    ∀ (l1 l2 : List Node), SafeAll impl κ (l1 ++ l2) env → SafeAll impl κ l1 env ∧ SafeAll impl κ l2 env
  | [], _, h => ⟨trivial, h⟩
  | _ :: l1, l2, h => ⟨⟨h.1, (safeAll_append l1 l2 h.2).1⟩, (safeAll_append l1 l2 h.2).2⟩

theorem safe_C1 (S κ : ℕ) : SafeAll (explutCircuit S) κ keyMidC1 (envG S κ) := by
  have h := safe_keyMid S κ
  rw [keyMid_split] at h
  exact (safeAll_append _ _ (safeAll_append _ _ h).1).2

/-! ### Sizes -/

section Sizes

variable (S κ : ℕ)

theorem hC2 : envG S κ "C2" = 2 * (dims S κ).K := by rw [env_C2, envD_K]
theorem hM4 : envG S κ "M4" = 4 * (dims S κ).K := by rw [env_M4, envD_K]
theorem hJ2 : envG S κ "J2" = 2 * (dims S κ).b := by rw [env_J2, envD_b]
theorem hBC : envG S κ "BC" = (dims S κ).mb + (dims S κ).K := by rw [env_BC, envD_mb, envD_K]
theorem hoH : envG S κ "oH" = 2 * ((dims S κ).mb + (dims S κ).K) := by rw [env_oH, hBC]
theorem hkE : envG S κ "kE" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) := by
  rw [env_kE, envD_W, hBC]
theorem hkL : envG S κ "kL" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) +
    2 ^ (dims S κ).b * (2 * (dims S κ).b * (2 * (dims S κ).K)) := by
  rw [env_kL, hkE, envD_W, hJ2, hC2]; ring
theorem hod : envG S κ "od" = nMPK (dims S κ) κ - 2 := by
  have := envD_P S κ; rw [env_P] at this; omega

/-- The sizes of the circuit in terms of abstract dimensions `D`. -/
structure EnvOK (D : Dims) : Prop where
  N : envG S κ "N" = D.N
  K : envG S κ "K" = D.K
  W : envG S κ "W" = 2 ^ D.b
  b : envG S κ "b" = D.b
  mb : envG S κ "mb" = D.mb
  C2 : envG S κ "C2" = 2 * D.K
  M4 : envG S κ "M4" = 4 * D.K
  J2 : envG S κ "J2" = 2 * D.b
  BC : envG S κ "BC" = D.mb + D.K
  oH : envG S κ "oH" = 2 * (D.mb + D.K)
  kE : envG S κ "kE" = 2 ^ D.b * (D.mb + D.K)
  kL : envG S κ "kL" = 2 ^ D.b * (D.mb + D.K) + 2 ^ D.b * (2 * D.b * (2 * D.K))
  od : envG S κ "od" = nMPK D κ - 2
  P : envG S κ "P" = nMPK D κ
  KC : envG S κ "KC" = nKey D

theorem envOK : EnvOK S κ (dims S κ) :=
  ⟨envD_N S κ, envD_K S κ, envD_W S κ, envD_b S κ, envD_mb S κ, hC2 S κ, hM4 S κ, hJ2 S κ,
    hBC S κ, hoH S κ, hkE S κ, hkL S κ, hod S κ, envD_P S κ, envD_KC S κ⟩

end Sizes

/-- Sizes and indices, evaluated in terms of the dimensions of `he : EnvOK S κ D`. -/
macro "ev " he:term : tactic => `(tactic| (
  simp (config := {decide := true, failIfUnchanged := false}) only [List.map_cons, List.map_nil,
    Index.eval, List.sum_cons, List.sum_nil, Size.eval, size_eval_lit, bindVar, ite_true, ite_false,
    ($he).N, ($he).K, ($he).W, ($he).b, ($he).mb, ($he).C2, ($he).M4, ($he).J2, ($he).BC, ($he).oH,
    ($he).kE, ($he).kL, ($he).od, Nat.add_zero, Nat.zero_add, Nat.zero_mul]))

end AdvancedCryptography.ExpLUT.Arch.KGC1
