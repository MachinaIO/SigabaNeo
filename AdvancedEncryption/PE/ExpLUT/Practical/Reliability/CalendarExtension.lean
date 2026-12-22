import PE.ExpLUT.Practical.Reliability.CalendarCursor

/-! All 640 physical status transitions refine Extension.indexed for the actual calendar words. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Cursor

theorem map_first {α β : Type} (g : α → β) (n : ℕ) (f : Fin n → Option α) :
    (Extension.first n f).map g = Extension.first n fun i => (f i).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Extension.first, Extension.first]
    cases f 0 with
    | none => exact ih (fun i => f i.succ)
    | some => rfl

abbrev slotCount := Extension.slots calendar
abbrev spec := Extension.parameters Extension.long

theorem sized : Lookup.Sized spec := by constructor <;> decide +kernel

variable (r : ℕ) (l : List Packet) (s : Fin slotCount)

def position (c : ℕ) := candidateStart c r + s.val*384

theorem fits (hl : keyWords r ≤ l.length) {c : ℕ} (hc : c < 5) :
    position r s c + 384 ≤ l.length := by
  have hs : s.val < slotCount := s.isLt
  have hx : slotCount*384 = E := by
    have he := ext_size
    rw [show Extension.width = 384*64 by rfl,← Nat.mul_assoc] at he
    unfold slotCount
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 64)
    exact he
  have h_end : s.val*384+383 < E := by
    rw [← hx]
    exact lt_of_lt_of_le (show s.val*384+383 < (s.val+1)*384 by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (by decide) _)
      (Nat.mul_le_mul_right 384 hs)
  have hb := between (r := r) ⟨c,hc⟩ ⟨s.val*384+383,h_end⟩
  change candidateStart c r + (s.val*384+383) < keyWords r ∧ _ at hb
  unfold position
  rw [show ∀ a b : ℕ, a+b+384 = (a+(b+383))+1 from by intros; omega]
  exact hb.1.trans_le hl

def fetch (cursor : ℕ) :=
  Lookup.probe spec l (position r s (cursor/128) + 3*(cursor%128))

def block (c : ℕ) :=
  Extension.slice (tape l)
    (Extension.offset slotCount (ColumnRetry.region calendar r) s.val c) Extension.width

def choices (c t : ℕ) :=
  if h : t < 128 then
    Extension.one Extension.long (BitString.block (block r l s c) (⟨t,h⟩ : Fin 128))
  else none

theorem exact_fetch (hl : keyWords r ≤ l.length) (c : ℕ) (hc : c < 5) (t : ℕ) (ht : t < 128) :
    fetch r l s (c*128+t) = some (choices r l s c t) := by
  have known : Extension.long = Extension.short ∨ Extension.long = Extension.long := .inr rfl
  have v := Extension.table_valid known
  have h := Lookup.block_at spec sized v l _ (fits r l s hl hc) ⟨t,ht⟩
  rw [Extension.one_eq known v] at h
  rw [fetch,(cursor (c := c) ht).1,(cursor (c := c) ht).2,choices,dite_eq_left ht,block,
    at_extension]
  exact h

theorem candidate (c : ℕ) :
    (column Extension.long.cutoff (choices r l s) c).map (Extension.encode calendar) =
    Extension.readCandidate Extension.long (Extension.encode calendar) (block r l s c) := by
  have he : (fun t : Fin 128 => choices r l s c t.val) =
      fun t : Fin 128 => Extension.one Extension.long (BitString.block (block r l s c) t) := by
    funext t
    rw [choices,dite_eq_left t.isLt]
  rw [column,he]
  change _ = Extension.applyCut Extension.long (Extension.encode calendar)
    (Extension.first 128 fun t => Extension.one Extension.long (BitString.block (block r l s c) t))
  generalize Extension.first 128 _ = z
  cases z with
  | none => rfl
  | some z =>
    change (cut Extension.long.cutoff (some z)).map (Extension.encode calendar) =
      if Extension.long.cutoff < z.natAbs then none else some (Extension.encode calendar z)
    simp only [cut,outside_iff]
    split <;> rfl

def tryFive := run Extension.long.cutoff 5 (fetch r l s) 640 0

theorem five (hl : keyWords r ≤ l.length) :
    (tryFive r l s).map (Option.map (Extension.encode calendar)) =
    some (Extension.first 5 fun c =>
      Extension.readCandidate Extension.long (Extension.encode calendar) (block r l s c.val)) := by
  rw [tryFive, show 640 = 128*5 by decide, exact_run _ _ _ _ (exact_fetch r l s hl),
    Option.map_some,map_first]
  simp only [candidate]

def physicalExtension :=
  gather fun s : Fin slotCount => ((tryFive r l s).join).map (Extension.encode calendar)

theorem extension_eq (hl : keyWords r ≤ l.length) :
    physicalExtension r l =
      (Extension.indexed Extension.long (Extension.encode calendar)
        slotCount (ColumnRetry.region calendar r) 4 (tape l)).1 := by
  dsimp only [physicalExtension,Extension.indexed]
  refine congrArg gather ?_
  funext i
  have h := five r l i hl
  cases he : tryFive r l i <;> rw [he] at h
  · cases h
  exact Option.some.inj h

#print axioms five
#print axioms extension_eq
end Cursor

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
