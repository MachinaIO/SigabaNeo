import SigabaNeoStd.Circuit.Run.Steps
import SigabaNeoStd.Circuit.RingOps.Buffers

/-! # Calls and copies writing whole ring elements -/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Run Cslib

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- A call writing a whole buffer. -/
theorem call_full {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n : ℕ} {g : ℕ → RR N K} (hsz : ∃ a, s.lookup out.buf = some a ∧ a.size = n * N)
    (hidx : out.idx.eval κ env = 0)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K n g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n g) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  obtain ⟨a, ha, hz⟩ := hsz
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K n g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_full ha hz fun a' ha' => ?_⟩
  rw [hw a' ha', hidx]

include hc in
/-- A call writing a part of a buffer. -/
theorem call_patch {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o k : ℕ} {f g : ℕ → RR N K} (h0 : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hok : o + k ≤ n)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K k g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (upd f o k g)) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K k g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_wr h0 (fun a ha => ?_) hok⟩
  rw [hw a ha, hidx]

include hc in
/-- **A copy of ring elements** at ring boundaries. -/
theorem copy_hasR {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s)
    {N K n o mm n' o' : ℕ} {f g : ℕ → RR N K} (hd : HasR N K s d.buf n f)
    (hsrc : HasR N K s src.buf n' g) (hdi : d.idx.eval κ env = o * N)
    (hsi : src.idx.eval κ env = o' * N) (hce : c.eval κ env = mm * N) (hom : o + mm ≤ n)
    (hom' : o' + mm ≤ n') :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      HasR N K s' d.buf n (upd f o mm fun q => g (o' + q))) (Node.run impl κ H (.copy d src c) env s) :=
  good_mono NF (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hasR_wr hd (fun a ha => by
      rw [← hdi, ← rdRef_hasR hsrc hsi hom', ← hce]; exact h3 a ha) hom⟩)
    (copy_vals impl κ H NF hc hsafe hs)

include hc in
/-- `call_patch` with the parameters evaluated. -/
theorem call_patch_eval {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o mm : ℕ} {f g : ℕ → RR N K} (hb : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hom : o + mm ≤ n) (pv : List ℕ)
    (hpv : ps.map (·.eval κ env) = pv)
    (hY : ∀ cs, op.component.meaning pv
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env pv))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (upd f o mm g)) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  call_patch impl κ H NF hc hsafe hs hb hidx hom (by rw [hpv]; exact hY)

include hc in
/-- `call_full` with the parameters evaluated. -/
theorem call_full_eval {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K mm : ℕ} {g : ℕ → RR N K} {a : Array ℕ} (ha : s.lookup out.buf = some a)
    (hz : a.size = mm * N) (hidx : out.idx.eval κ env = 0) (pv : List ℕ)
    (hpv : ps.map (·.eval κ env) = pv)
    (hY : ∀ cs, op.component.meaning pv
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env pv))) cs = [rlist N K mm g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf mm g) (Node.run impl κ H (.call op ps ins [out]) env s) :=
  call_full impl κ H NF hc hsafe hs ⟨_, ha, hz⟩ hidx (by rw [hpv]; exact hY)

end SigabaNeo.Circuit.RingOps
