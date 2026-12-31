import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Feed

/-!
# The gadget tape cursor

Each live word carries one valid bit. This is the circuit encoding of
the remaining length, including short prefixes and a partly available
suffix. Advancing the cursor shifts all live words together.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib.Probability
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes

variable {C : Context} {r : C.Input} {m n k h : ℕ} {u : Lanes.Cursor}

def OnTape (v : BitVec n) (u : Cursor) : Prop :=
  ∀ i, blockAt 65 v i = BitVec.ofBool (decide (i < u.left)) ++ wordBits (u.word (u.pos+i))

def buffer (a : Feed C n) : Word C (65*n) :=
  tabulate n (fun i ↦ (Word.constant 1 1).cat (a i))

theorem buffer_eq {a : Feed C n} {v : Words64 n} (ha : Reads r a v) :
    OnTape ((buffer a).bits r) (Cursor.ofTape v) := by
  let x := fun i ↦ BitVec.ofBool true ++ wordBits (v i)
  have he : (buffer a).bits r = arrayBits n x := by
    apply tabulate_eq
    intro i
    rw [Word.bits_cat, Word.bits_constant, readBits (ha i)]
    rfl
  intro i
  change _ = BitVec.ofBool (decide (i < n)) ++
    wordBits (if h : 0+i < n then v ⟨0+i,h⟩ else 0)
  by_cases h : i < n
  · simp only [he, Nat.zero_add, h, ↓reduceDIte, decide_true]
    exact arrayBits_at x ⟨i,h⟩
  · rw [blockAt, past _ (Nat.mul_le_mul_left 65 (not_lt.mp h))]
    simp only [Nat.zero_add, h, ↓reduceDIte, decide_false]
    exact (by decide : (0#65) = BitVec.ofBool false ++ wordBits 0)

variable {a : Word C n}

theorem OnTape.skip (h : OnTape (a.bits r) u) (j : ℕ) :
    OnTape ((advance a 65 j).bits r) (u.skip j) := by
  intro i
  rw [advance_eq, h, Cursor.left_skip, Cursor.skip]
  simp only [Nat.add_assoc]
  have he : j+i < u.left ↔ i < u.left - j := by omega
  rw [decide_eq_decide.mpr he]

theorem OnTape.length (h : OnTape (a.bits r) u) (hn : n = 65*m) : u.left ≤ m := by
  by_contra! he
  have hv := h m
  rw [blockAt, past _ hn.le, decide_eq_true he] at hv
  have hl := congrArg (BitVec.extractLsb' 64 1) hv
  rw [BitVec.extractLsb'_append_eq_left] at hl
  exact (by decide : (0#65).extractLsb' 64 1 ≠ BitVec.ofBool true) hl

def nextWord (a : Word C n) (i : ℕ) : U64 C := (atBlock a 65 i).slice 0 64

theorem nextWord_eq (ha : OnTape (a.bits r) u) (i : ℕ) :
    ((nextWord a i).bits r).toNat = (u.word (u.pos + i)).val := by
  rw [nextWord, Word.bits_slice, atBlock_eq, ha, BitVec.extractLsb'_append_eq_right,
    wordBits_val]

def hasWords (a : Word C n) (k : ℕ) := isSet (atBlock a 65 (k-1)) 64

theorem hasWords_eq (ha : OnTape (a.bits r) u) (hk : 0 < k) :
    (hasWords a k).test r = true ↔ k ≤ u.left := by
  rw [hasWords, isSet_eq, atBlock_eq, ha, BitVec.testBit_toNat, BitVec.getLsbD_append,
    ite_eq_right (by decide : ¬64 < 64), BitVec.getLsbD_ofBool]
  simp only [Nat.sub_self, decide_true, Bool.true_and, decide_eq_true_eq]
  omega

def readDraw (h : ℕ) (e : Shape) (t : Word C 128) (a : Word C n) : Word C 130 :=
  let extra := if 2^21 < h then nextWord a 1 else Word.constant 64 0
  let w := advance a 65 (stepWords h)
  draw h e t (nextWord a 0) extra (nextWord w 0) (nextWord w 1) (nextWord w 2)

variable {s c : ℝ} {f : Source s c h} {e : Shape} {x : ℤ}

noncomputable def reading [NeZero h] (f : Source s c h) (u : Cursor) :=
  (request f (u.take (stepWords h))).result ((u.skip (stepWords h)).take 3)

theorem readDraw_eq [NeZero h] (he : Ready f e x) {t : Word C 128}
    (ht : t.bits r = BitVec.ofInt 128 x) (ha : OnTape (a.bits r) u) :
    (readDraw h e t a).bits r = answer (reading f u) := by
  rw [reading, request_result f he.fits]
  apply draw_eq he ht
  · exact nextWord_eq ha 0
  · unfold extraWord
    split
    · exact nextWord_eq ha 1
    · rw [Word.bits_constant]
      rfl
  · exact nextWord_eq (ha.skip _) 0
  · exact nextWord_eq (ha.skip _) 1
  · exact nextWord_eq (ha.skip _) 2

def cost (h : ℕ) (a : Option ℤ × Bool) :=
  stepWords h + if a.2 then 3 else 0

theorem cost_pos (h : ℕ) (a : Option ℤ × Bool) : 0 < cost h a := by
  unfold cost stepWords
  split <;> omega

theorem reading_support (p : Scale s h) (hf : Double.PTX.Supported f) (u : Cursor) :
    (@reading h s c p.ne f u).1 ∈ (@Geometric.proposal s c h p.ne).support := by
  let := p.ne
  rw [← marked_proj f p, ← request_law f hf, PMF.mem_support_map_iff]
  refine ⟨reading f u, ?_, rfl⟩
  rw [trialLaw, PMF.mem_support_bind_iff]
  refine ⟨u.take (stepWords h), PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [Request.law, PMF.mem_support_map_iff]
  exact ⟨(u.skip (stepWords h)).take 3, PMF.mem_support_uniformOfFintype _, rfl⟩

open scoped ENNReal

theorem run_reading {α : Type} {next : ℤ → Plan α k}
    (p : Scale s h) (hf : Double.PTX.Supported f) (hw : stepWords h ≤ m)
    (rest : ∀ z, Script (1/2^18) m (next z)) (u : Cursor) :
    let a := @reading h s c p.ne f u
    u.run (.step (slot f p hf hw) rest) = if cost h a ≤ u.left then
      Lanes.more (slot f p hf hw) rest a.1 (u.skip (cost h a)) else none := by
  let := p.ne
  by_cases hh : stepWords h ≤ u.left
  · rw [Lanes.run_step _ _ _ hh]
    change Lanes.resume (request f (u.take (stepWords h))) (u.skip (stepWords h))
      (Lanes.more (slot f p hf hw) rest) = _
    unfold reading
    cases request f (u.take (stepWords h)) with
    | now z => simp only [Lanes.resume, cost, Request.result, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, hh]
    | tie g =>
      simp only [Lanes.resume, Cursor.left_skip, cost, Request.result, ↓reduceIte, Cursor.skip_skip]
      split
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega)]
  · rw [Cursor.short _ _ _ (not_le.mp hh)]
    dsimp only
    rw [ite_eq_right (by unfold cost; omega)]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
