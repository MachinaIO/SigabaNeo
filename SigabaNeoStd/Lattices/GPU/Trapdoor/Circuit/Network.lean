import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Online

/-!
# The complete preimage network

The expanded trapdoor, row bound and Gram tables are key-dependent.
The candidate selector and the online phase share these wires. Only
successful runs expose the signed coefficient buffer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

open SigabaNeo.Fixed.Unsigned (blockAt)

variable {key : Tiles C (w*136)} {a : PublicPort C w} {target : Tile C} {u : Target}

def generate (b : ℕ) (key : Tiles C (w*136)) (a : PublicPort C w) (target : Tile C)
    (v : SampleTape C b w) : Candidate C w :=
  bind4 (key.cat (extendKey key)) (a.cat target) (prepare key) v fun pair arg z v ↦
    bind4 pair arg (offlineArray b (highPart pair) (lowPart pair) z (firstPart (tapeFeed v))) v
      fun pair arg x v ↦ onlineStage b (highPart pair) (lowPart pair) (highPart arg)
        (lowPart arg) x v

theorem generate_eq (h : Generated b pub t) (hk : key.bits r = secretBits t)
    (ha : a.bits r = publicBits pub) (hu : target.bits r = coefficients u)
    (v : SampleTape C b w) :
    Represents r (generate b key a target v) (rowBits finSumFinEquiv)
      (Layout.samplePre h u (Hardware.tapeBytes (v.bits r).toFin)) := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  unfold generate
  apply Represents.bind4
  intro D s pair arg z tape hp he hz hv
  rw [Word.bits_cat, extendKey_eq hk ht, hk] at hp
  rw [Word.bits_cat, ha, hu] at he
  have hl := reads_transport (tapeFeed_eq v r) hv
  have hf := offlineArray_eq h (highPart_eq hp) (lowPart_eq hp) (hz.trans (prepare_eq h hk))
    (a := firstPart (tapeFeed tape))
    (v := fun i ↦ Layout.words (Layout.sampleWords b w) (Hardware.tapeBytes (v.bits r).toFin)
      (i.castAdd (Layout.onlineWords b w))) (fun _ ↦ hl _)
  apply Represents.bind4
  intro E f p y x t' hq hy hx ht'
  exact onlineStage_eq h (highPart_eq (hq.trans hp)) (lowPart_eq (hq.trans hp))
    (highPart_eq (hy.trans he)) (lowPart_eq (hy.trans he)) (hf.transport hx)
    (reads_transport hl ht')

def outputBits {n : ℕ} (z : Layout.Output n) : BitVec (1+64*n) :=
  BitVec.ofBool (!z.ok) ++ arrayBits n (fun i ↦ (z.x i).toBitVec)

def readOutputBits {n : ℕ} (v : BitVec (1+64*n)) : Layout.Output n :=
  ⟨!(v.getLsbD (64*n)), fun i ↦ Int64.ofBitVec (blockAt 64 (v.extractLsb' 0 (64*n)) i)⟩

theorem readOutputBits_eq {n : ℕ} (z : Layout.Output n) : readOutputBits (outputBits z) = z := by
  cases z with
  | mk ok x =>
    simp only [readOutputBits, outputBits, BitVec.extractLsb'_append_eq_right,
      arrayBits_at, Int64.ofBitVec_toBitVec, BitVec.getLsbD_append, lt_self_iff_false,
      ↓reduceIte, Nat.sub_self, BitVec.getLsbD_ofBool, decide_true, Bool.true_and, Bool.not_not]

def publish (x : Candidate C w) : Word C (1+64*((136+w)*1024)) :=
  x.share (.constant 0 0) fun y _ ↦
    (flagWord (ok y).inv).cat (Word.choose (ok y) (values y) (.constant _ 0))

theorem publish_eq {x : Candidate C w} {v : Option (Generated.Coordinates w)}
    (hx : Represents r x (rowBits finSumFinEquiv) v) :
    (publish x).bits r = outputBits (Layout.encode v) := by
  unfold publish
  apply Word.share_eq
  intro D s y _ hy _
  have he := hx.transport hy
  rw [Word.bits_cat, flagWord_eq, Word.bits_choose, Flag.test_inv, he.1]
  cases v with
  | none =>
    rw [Option.isSome_none, ite_eq_right (by decide), Word.bits_constant, outputBits, Layout.encode]
    congr 1
    apply SigabaNeo.Fixed.Unsigned.block_ext
    intro i hi
    rw [show i = (⟨i,hi⟩ : Fin ((136+w)*1024)).val from rfl, arrayBits_at, blockAt,
      BitVec.extractLsb'_zero]
    rfl
  | some p =>
    rw [Option.isSome_some, ite_eq_left rfl, he.2 _ rfl, output_row]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
