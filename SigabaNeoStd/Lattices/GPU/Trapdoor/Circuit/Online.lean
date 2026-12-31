import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Offline
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Syndrome

/-!
# The online phase and its failure signal

A failed offline attempt cannot be revived by the digit tape. For a
complete proposal the residual feeds the gadget sampler once, followed
by the short correction at that proposal.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

open Stream Cslib.Probability

set_option synthInstance.maxSize 2048

variable {key aux : Tiles C (w*136)} {x : Candidate C w} {target : Tile C}
  {u : Target} {p : Generated.Coordinates w}

theorem Represents.bind4 {m n i j k : ℕ} {α : Type} {f : α → BitVec (64*k)}
    {out : Option α} {a : Word C m} {b : Word C n} {c : Word C i} {d : Word C j}
    {body : {D : Context} → Word D m → Word D n → Word D i → Word D j → Result D k}
    (step : ∀ {D : Context} (s : D.Input) (v : Word D m) (w : Word D n)
      (y : Word D i) (z : Word D j), v.bits s = a.bits r → w.bits s = b.bits r →
        y.bits s = c.bits r → z.bits s = d.bits r → Represents s (body v w y z) f out) :
    Represents r (bind4 a b c d body) f out := by
  obtain ⟨D,s,v,w,y,z,hv,hw,hy,hz,he⟩ := bind4_view a b c d body r
  exact (step s v w y z hv hw hy hz).transport he

def applyDigits (b : ℕ) (key aux : Tiles C (w*136)) (x : Rows C (136+w))
    (y : Result C (w*1024)) : Candidate C w :=
  (flagWord (ok y)).cat (sumRows x (correction b key aux (values y)))

theorem applyDigits_eq (h : Generated b pub t) {x : Rows C (136+w)}
    {y : Result C (w*1024)} {rands : Run.Online b w}
    {v : Fin (flatRows Unit 1024) → ZMod 2013265921}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hx : x.bits r = rowBits finSumFinEquiv p)
    (hy : Represents r y (rowBits (.refl _)) (Run.digits h v rands)) :
    Represents r (applyDigits b key aux x y) (rowBits finSumFinEquiv)
      ((Run.digits h v rands).map (fun z ↦ p + Recovery.outputCorrection b t z)) := by
  refine ⟨by rw [applyDigits, ok_cat, hy.1, Option.isSome_map], ?_⟩
  intro z hz
  obtain ⟨d,he,rfl⟩ := Option.map_eq_some_iff.mp hz
  have hm : some d ∈ (digitLaw (widths h.base h.cover) v).support := by
    rw [← Run.digits_law h, PMF.mem_support_map_iff]
    exact ⟨rands, PMF.mem_support_uniformOfFintype _, he⟩
  have hl := (digitLaw_support _ hm).2
  rw [applyDigits, values_cat, Recovery.outputCorrection_eq h hl]
  exact finishRows_eq h hk hd hx (hy.2 d he) hl

abbrev SampleTape (C : Context) (b w : ℕ) := Word C (8*(8*Layout.sampleWords b w))

def tapeFeed (v : SampleTape C b w) : Feed C (Layout.sampleWords b w) := fun i ↦ v.atWord i

private theorem tape_at {n : ℕ} (a : Word C (8*(8*n))) (r : C.Input) (i : Fin n) :
    ((a.atWord i).bits r).toNat = (Layout.words n (Hardware.tapeBytes (a.bits r).toFin) i).val := by
  change ((a.atWord i).value r).toNat = (PtxSym.wordAt (Hardware.tapeBytes (a.bits r).toFin) i).toNat
  rw [Word.value_atWord, wordAt_tape]

theorem tapeFeed_eq (a : SampleTape C b w) (r : C.Input) :
    Reads r (tapeFeed a) (Layout.words (Layout.sampleWords b w)
      (Hardware.tapeBytes (a.bits r).toFin)) :=
  fun i ↦ tape_at a r i

theorem reads_transport {D : Context} {s : D.Input} {a : SampleTape C b w}
    {v : SampleTape D b w} {l : Words64 (Layout.sampleWords b w)}
    (ha : Reads r (tapeFeed a) l) (hv : v.bits s = a.bits r) :
    Reads s (tapeFeed v) l := by
  intro i
  have hi := ha i
  simp only [tapeFeed, Word.atWord, Word.bits_slice, hv] at hi ⊢
  exact hi

theorem Represents.take {m : ℕ} {α : Type} {f : α → BitVec (64*m)} {out : Option α}
    {x y : Result C m} {d : Flag C} (hd : d.test r = true)
    (hx : Represents r x f out) : Represents r (Word.choose d x y) f out :=
  hx.transport (by rw [Word.bits_choose, ite_eq_left hd])

def onlineStage (b : ℕ) (key aux : Tiles C (w*136)) (a : PublicPort C w) (target : Tile C)
    (x : Candidate C w) (v : SampleTape C b w) : Candidate C w :=
  bind4 (key.cat aux) x (residual a (values x) target) v fun pair x y t ↦
    Word.choose (ok x)
      (bind4 (highPart pair) (lowPart pair) (values x)
        (digitArray b w y (lastPart (tapeFeed t))) fun k d u z ↦ applyDigits b k d u z)
      (halt _ false)

theorem onlineStage_eq (h : Generated b pub t) {a : PublicPort C w}
    {v : SampleTape C b w} {l : Words64 (Layout.sampleWords b w)}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (ha : a.bits r = publicBits pub) (hu : target.bits r = coefficients u)
    (hx : Represents r x (rowBits finSumFinEquiv) (Run.perturb h (Layout.sample b w l).1))
    (hv : Reads r (tapeFeed v) l) :
    Represents r (onlineStage b key aux a target x v) (rowBits finSumFinEquiv)
      (Run.samplePre h u (Layout.sample b w l)) := by
  unfold onlineStage
  apply Represents.bind4
  intro D s pair q y a' hpair hq hy ha'
  have hq' := hx.transport hq
  rw [Word.bits_cat, hk, hd] at hpair
  simp only [Run.samplePre, Run.finish, Run.onlineDigits]
  cases he : Run.perturb h (Layout.sample b w l).1 with
  | none =>
    refine (Represents.failure s _).transport ?_
    rw [Word.bits_choose, hq'.1, he]
    rfl
  | some p =>
    have hm : some p ∈ (offline h).support := by
      rw [← Run.perturb_law h, PMF.mem_support_map_iff]
      exact ⟨_, PMF.mem_support_uniformOfFintype _, he⟩
    have hp := Lifting.proposal_bound (offline_support h hm)
    have hr := hy.trans (residual_eq ha (hx.2 p he) hu h.digits hp)
    have ht := reads_transport hv ha'
    have ht' := digitArray_eq h hr
      (a := lastPart (tapeFeed a')) (l := fun i ↦ l (i.natAdd (128*Layout.perturbWords b w)))
      (fun _ ↦ ht _)
    rw [coeffOrder_sub] at ht'
    apply Represents.take (by rw [hq'.1, he]; rfl)
    apply Represents.bind4
    intro E f k d u' z hk' hd' hu' hz
    exact applyDigits_eq h (hk'.trans (highPart_eq hpair)) (hd'.trans (lowPart_eq hpair))
      (hu'.trans (hq'.2 p he)) (ht'.transport hz)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
