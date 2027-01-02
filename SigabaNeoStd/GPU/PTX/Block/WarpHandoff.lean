import SigabaNeoStd.GPU.PTX.Block.WarpProgram

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Pass between per-lane proofs and collective execution at the first exchange. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def words (ρ : Bank) (k : Fin 32) : SymRegs := ρ.map fun p => (p.1,UInt64.ofNat (p.2 k))

def Fits (ρ : Bank) (k : Fin 32) := ∀ p ∈ ρ, p.2 k < 2^64

variable {ρ σ : Bank} {pc q : ℕ} {s : Thread} {e : Env Reg Loc}

private theorem lookup (k : Fin 32) (r : Reg) :
    look (words ρ k) r = (find ρ r).map (fun v => UInt64.ofNat (v k)) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    rcases p with ⟨d,x⟩
    change look ((d,UInt64.ofNat (x k)) :: words ρ k) r = _
    rw [look,find]
    cases Nat.beq d r <;> simp [ih]

private theorem found {r : Reg} {v : Value} (h : find ρ r = some v) : (r,v) ∈ ρ := by
  induction ρ with
  | nil => cases h
  | cons p ρ ih =>
    rcases p with ⟨d,x⟩
    rw [find] at h
    cases h' : Nat.beq d r <;> rw [h'] at h
    · exact .tail _ (ih h)
    · obtain rfl := Nat.eq_of_beq_eq_true h'
      cases h
      exact .head _

theorem of_words (h : Abs s pc (words ρ e.lane)) (ok : Fits ρ e.lane) :
    Holds e s pc ρ := by
  refine ⟨h.1,h.2.1,?_⟩
  intro d v hv
  have hh := h.2.2 d (UInt64.ofNat (v e.lane)) (by rw [lookup,hv];rfl)
  rwa [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (ok _ (found hv))] at hh

theorem Holds.words (h : Holds e s pc ρ) (ok : Fits ρ e.lane) :
    Abs s pc (Warp.words ρ e.lane) := by
  refine ⟨h.safe,h.line,?_⟩
  intro d a ha
  rw [lookup] at ha
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [h.get _ _ hv,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (ok _ (found hv))]

variable {n : ℕ} {P : Machine (Threads n)} {c : Fin n} {w : Fin 8}
    {x : State (Threads n)} {N : Mem} {R W : WriteSet}

def Interval (P : Machine (Threads n)) (c : Fin n) (w : Fin 8)
    (pc : ℕ) (ρ : Bank) (q : ℕ) (σ : Bank) :=
  ∃ j δ, Local P (warpOf c w) pc ρ j δ ∧ MeetAt P (warpOf c w) j δ ∧
    ∀ u, Pending P (warpOf c w) u j δ →
      ∃ v, Segment P (warpOf c w) u v ∧ Pending P (warpOf c w) v q σ

theorem Interval.enter (h : Interval P c w pc ρ q σ) (d : Geometry P)
    (rd wr : Threads n → WriteSet)
    (inputs : ∀ t, warpOf c w t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, warpOf c w t ∧ wr t l)
    (free : ∀ t u, warpOf c w t → warpOf c w u →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (load : ∀ t, warpOf c w t → ∃ a, Lane P t (rd t) x.mem N (x.thread t) a (wr t) ∧
      Holds (P.env t) a pc ρ) :
    ∃ y, Spec P (warpOf c w) 1 R W x ⟨y.thread,N⟩ ∧ Pending P (warpOf c w) y q σ := by
  classical
  obtain ⟨j,δ,localSteps,meet,run⟩ := h
  have ready : ∀ t, warpOf c w t → ∃ b, Lane P t (rd t) x.mem N (x.thread t) b (wr t) ∧
      Holds (P.env t) b j δ := by
    intro t ht
    obtain ⟨a,pre,ha⟩ := load t ht
    obtain ⟨b,l,hb⟩ := localSteps t ht a ha N
    have link : Lane P t blank x.mem N a b blank :=
      l.toSpec rfl rfl (fun _ e => e.elim) (fun _ _ => rfl)
    have go := pre.follow link (fun _ e => e.elim) (fun _ _ e => e.elim)
    simp only [blank,or_false] at go
    exact ⟨b,go,hb⟩
  let : Nonempty Thread := ⟨{}⟩
  choose! f go hf using ready
  let u : State (Threads n) := ⟨f,N⟩
  have init : Spec P (warpOf c w) 1 R W x u :=
    warpLanes d rd wr inputs outputs free go fun t ht =>
      .inr ⟨.exchange .warp,by decide,meet t ht _ (hf _ ht)⟩
  obtain ⟨v,r,p⟩ := run u fun t ht => ⟨_,Lane.nil _,hf t ht⟩
  have part : Segment P (warpOf c w) u ⟨v.thread,N⟩ :=
    r.change (.refl _) ⟨fun _ _ => rfl,fun _ e => e.elim⟩
  refine ⟨v,?_,p⟩
  simpa only [blank,or_false] using init.seq part (fun _ e => e.elim) (fun _ _ _ => rfl)

end PtxSym.Block.Warp
