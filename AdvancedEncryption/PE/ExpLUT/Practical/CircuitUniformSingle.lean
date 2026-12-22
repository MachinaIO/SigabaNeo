import PE.ExpLUT.Practical.CircuitUniformOnline

/-! One machine emitting the final gate description directly.
The public packet holds an arithmetic layout and numerical parameters.
The same proof supports other source encodings once their two projections
are proved polynomial time. Specializing to a fixed arithmetic layout
eliminates the first field altogether. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Uniform.KeyNet (Matches)
open BlockSampler SpectralSampler FinitePE
open Portable (Shape encShape shape)
open RationalTape.Auto (Input encInput)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

/-- Neither controller nor linked program is part of the input. -/
abbrev Packet := Shape × Input
abbrev encPacket := encPair encShape encInput
def packet (t : ℕ) (s : Schedule) (j : StageId) : Packet :=
  (shape h (ready z a) (span s), numeric p d t s j)

theorem packet_eq (ht : 0 < t) (s : Schedule) (j : StageId) :
    RationalTape.Auto.generate (packet h z a t s j) = run h z a t s j := by
  rw [run_eq h z a ht,packet,numeric,Cached.payload_eq]
  rfl

variable {A : Type} {E : A ↪ List Bool} {read : A → Packet}

/-- A finite transition table and one clock polynomial independent of
the public family, depth, schedule, stage and source length. -/
structure Single {A : Type} (E : A ↪ List Bool) (read : A → Packet) where
  device : Device
  c : ℕ
  e : ℕ
  exact : ∀ x n, (E x).length ≤ n →
    (device.machine (c*(n+1)^e)).run (E x) = PMF.pure (RationalTape.Auto.generate (read x))

theorem single (v : ComputableTidilyInPolyTime read E encPacket) : Nonempty (Single E read) := by
  obtain ⟨k,S,fin,m,c,e,_,_,_,u⟩ := Batch.timed (RationalTape.Auto.generator_pt.comp v)
  let i := Finite.equivFin S
  refine ⟨Device.pack i m.q₀ m.tr,c,e,?_⟩
  intro x n l
  rw [Device.pack_run,Device.normalize]
  exact u x n l

theorem universal_packet : Nonempty (Single encPacket id) :=
  single (of_eq (fun _ => rfl))

theorem numeric_only (q : Shape) :
    Nonempty (Single encInput (fun x => (q,x))) :=
  single (prod (const q) (of_eq (fun _ => rfl)))

theorem from_dimensions {D : Type} (F : D ↪ List Bool) (blocks : D × Input → Shape)
    (v : ComputableTidilyInPolyTime blocks (encPair F encInput) encShape) :
    Nonempty (Single (encPair F encInput) (fun x => (blocks x,x.2))) :=
  single (prod v (snd _ _))

namespace Single
variable (u : Single E read)

def machine (n : ℕ) := u.device.machine (u.c*(n+1)^u.e)

theorem clock (n : ℕ) : (u.machine n).time = u.c*(n+1)^u.e := rfl
theorem constant (n : ℕ) : (u.machine n).descLen = (u.machine 0).descLen := rfl

theorem cost {N : ℕ → ℕ} {g : ℕ} (v : PolyCost N g) :
    PolyCost (fun i => (u.machine (N i)).cost) (g*u.e) := by
  have a := (v.add (PolyCost.const 1)).weaken (b := g) (by simp)
  have b := (PolyCost.const u.c).mul (a.pow u.e)
  exact (b.add (PolyCost.const (u.machine 0).descLen)).weaken (by simp)

theorem produces (ht : 0 < t) (s : Schedule) (j : StageId) (x : A)
    (e : read x = packet h z a t s j) :
    Result u.machine (E x) (run h z a t s j) (select (protocol h z ht s) j) := by
  have r := concrete h z a ht s j
  refine ⟨fun _ => Device.deterministic _ _,fun n l => ?_,r.correct,r.replay⟩
  rw [machine,u.exact x n l,e,packet_eq h z a ht]

theorem stage (s : Schedule) (j : StageId) (x : A)
    (e : read x = packet h z a p.tMax s j) :
    Result u.machine (E x) (run h z a p.tMax s j) (select (wanted h z s) j) := by
  have v := produces h z a u h.alg.2.2.2.2.2.2.2.1 s j x e
  rwa [protocol_eq] at v

end Single

variable {p' : ℕ → Params} {P' : ∀ i, Profile (p' i)} {d' t' : ℕ → ℕ}
  (H : ∀ i, Fits (p' i)) (Z : ∀ i, Initialized (P' i) factors)
  (B : ∀ i, Matches (profileData (p' i) (d' i)) (P' i))
  (T : ∀ i, 0 < t' i) {s : ℕ → Schedule} (J : ℕ → StageId) {g : ℕ}

theorem Single.resources (u : Single E read) (v : RawGrowth p' d' t' s g)
    (X : ℕ → A) {r : ℕ} (l : PolyCost (fun i => (E (X i)).length) r)
    (e : ∀ i, read (X i) = packet (H i) (Z i) (B i) (t' i) (s i) (J i)) :
    let Y := fun i => run (H i) (Z i) (B i) (t' i) (s i) (J i)
    PolyCost (fun i => (u.machine (E (X i)).length).cost) (r*u.e) ∧
    Assembler.Budget Y (14*g) ∧
    ∀ i, Result u.machine (E (X i)) (Y i)
      (select (protocol (H i) (Z i) (T i) (s i)) (J i)) :=
  ⟨u.cost l,(closed H Z B T J v).2.2.2.2.2.1,
    fun i => u.produces (H i) (Z i) (B i) (T i) (s i) (J i) _ (e i)⟩

def shipment (t' : ℕ → ℕ) (s : ℕ → Schedule) (i : ℕ) :=
  packet (H i) (Z i) (B i) (t' i) (s i) (J i)

include T in
theorem packet_size (v : RawGrowth p' d' t' s g) :
    PolyCost (fun i => (encPacket (shipment (t' := t') H Z B J s i)).length) (6*g) := by
  have w := closed H Z B T J v
  have u := (w.1.add w.2.2.1).weaken (b := 6*g) (by omega)
  apply u.mono
  intro i
  simp only [shipment,packet,encPacket,Switch.source,Switch.encSource,panel,Switch.board,
    Switch.encBoard,length_encPair]
  omega

theorem Single.packed (u : Single encPacket id) (v : RawGrowth p' d' t' s g) :
    let X := fun i => encPacket (packet (H i) (Z i) (B i) (t' i) (s i) (J i))
    let Y := fun i => run (H i) (Z i) (B i) (t' i) (s i) (J i)
    PolyCost (fun i => (X i).length) (6*g) ∧
    PolyCost (fun i => (u.machine (X i).length).cost) (6*g*u.e) ∧
    Assembler.Budget Y (14*g) ∧
    ∀ i, Result u.machine (X i) (Y i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  have l := packet_size H Z B T J v
  exact ⟨l,u.resources H Z B T J v _ l (fun _ => rfl)⟩

/-- For varying layouts the only missing producer is the map from the
structural description and raw numerical input to reusable blocks. An
arbitrary bound on the size of its output does not establish this premise. -/
theorem Single.compact {D : Type} {F : D ↪ List Bool} {blocks : D × Input → Shape}
    (u : Single (encPair F encInput) (fun x => (blocks x,x.2))) (v : RawGrowth p' d' t' s g)
    (data : ℕ → D) (l : PolyCost (fun i => (F (data i)).length) g)
    (ok : ∀ i, blocks (data i,numeric (p' i) (d' i) (t' i) (s i) (J i)) =
      shape (H i) (ready (Z i) (B i)) (span (s i))) :
    let X := fun i => encPair F encInput (data i,numeric (p' i) (d' i) (t' i) (s i) (J i))
    let Y := fun i => run (H i) (Z i) (B i) (t' i) (s i) (J i)
    PolyCost (fun i => (X i).length) g ∧
    PolyCost (fun i => (u.machine (X i).length).cost) (g*u.e) ∧
    Assembler.Budget Y (14*g) ∧
    ∀ i, Result u.machine (X i) (Y i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  let X := fun i => (data i,numeric (p' i) (d' i) (t' i) (s i) (J i))
  have m := (closed H Z B T J v).2.2.1
  have w : PolyCost (fun i => (encPair F encInput (X i)).length) g := by
    apply (((((PolyCost.const 2).mul l).add (PolyCost.const 1)).add m).weaken (b := g) (by simp)).mono
    intro i
    rw [length_encPair]
  refine ⟨w,u.resources H Z B T J v X w ?_⟩
  intro i
  exact Prod.ext (ok i) rfl

/-- When only the input changes, the machine has no structural field
on its tape. The bounds include the same serialized program as before. -/
theorem Single.numeric {q : Shape} (u : Single encInput (fun x => (q,x)))
    (v : RawGrowth p' d' t' s g)
    (same : ∀ i, q = shape (H i) (ready (Z i) (B i)) (span (s i))) :
    let X := fun i => encInput (Tables.numeric (p' i) (d' i) (t' i) (s i) (J i))
    let Y := fun i => run (H i) (Z i) (B i) (t' i) (s i) (J i)
    PolyCost (fun i => (X i).length) g ∧
    PolyCost (fun i => (u.machine (X i).length).cost) (g*u.e) ∧
    Assembler.Budget Y (14*g) ∧
    ∀ i, Result u.machine (X i) (Y i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  have w := (closed H Z B T J v).2.2.1
  exact ⟨w,u.resources H Z B T J v _ w (fun i => Prod.ext (same i) rfl)⟩

theorem Single.classical (u : Single encPacket id) (j : StageId) :
    Result u.machine (encPacket (packet h z a p.tMax Cached.classical j))
      (run h z a p.tMax Cached.classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have r := u.stage h z a Cached.classical j (packet h z a p.tMax Cached.classical j) rfl
  have b := classical_program h z a j
  exact ⟨r.deterministic,r.build,b.correct,b.replay⟩

end ExpLUTSaved.Uniform.Tables
