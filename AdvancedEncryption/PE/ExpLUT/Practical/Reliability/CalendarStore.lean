import PE.ExpLUT.Practical.Reliability.CalendarStages
import PE.ExpLUT.Practical.PracticalDispatch
import PE.ExpLUT.Practical.ExtensionCorrespondence

/-! A common immutable byte store for the indexed sampler and the exact finite protocol. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

abbrev Packet := Fin 8 → UInt8
abbrev Store (n : ℕ) := Fin n → Packet

def bytes (l : List Packet) : List UInt8 := l.flatMap List.ofFn
def tape (l : List Packet) := bytesMSB (bytes l)

def unsigned (w : Packet) : Extension.Word :=
  ⟨(assemble (List.ofFn w)).toNat, UInt64.toNat_lt _⟩

theorem bytes_append (l r : List Packet) : bytes (l++r) = bytes l ++ bytes r := by
  rw [bytes,List.flatMap_append]; rfl

theorem tape_append (l r : List Packet) : tape (l++r) = tape l ++ tape r := by
  rw [tape,bytes_append,bytesMSB,List.flatMap_append]; rfl

theorem tape_cons (a : Packet) (l : List Packet) :
    tape (a::l) = bytesMSB (List.ofFn a) ++ tape l := by
  rw [tape,bytes,List.flatMap_cons,bytesMSB,List.flatMap_append]; rfl

theorem lengthBytes (w : Packet) : (bytesMSB (List.ofFn w)).length = 64 := by
  rw [byte_length,List.length_ofFn]

theorem tape_size (l : List Packet) : (tape l).length = l.length*64 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [tape_cons,List.length_append,lengthBytes,ih,List.length_cons]
    omega

/-- Slice whole words on either side of the MSB encoding. -/
theorem take_drop (l : List Packet) (j : ℕ) (hj : j ≤ l.length) :
    (tape l).take (j*64) = tape (l.take j) ∧
    (tape l).drop (j*64) = tape (l.drop j) := by
  have h := tape_append (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  have hs : (tape (l.take j)).length = j*64 := by
    rw [tape_size,List.length_take,min_eq_left hj]
  rw [h,← hs,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

theorem access (l : List Packet) (j : ℕ) (hj : j < l.length) :
    slot (tape l) (j*64) 64 = bytesMSB (List.ofFn l[j]) := by
  rw [slot,(take_drop l j hj.le).2,List.drop_eq_getElem_cons hj,tape_cons]
  exact lengthBytes l[j] ▸ List.take_left

/-- The strided read and the finite sampler agree on any requested
word, even if earlier draws consumed fewer than 128 trials. -/
theorem indexed {n : ℕ} (d : Read) (h : d.guard n) (s : Store n) (x : d.Index) :
    (unsigned (s ⟨d.word x,Read.inside h x⟩)).val =
    ofMSB (slot (tape (List.ofFn s)) (d.word x*64) 64) := by
  have hi : d.word x < (List.ofFn s).length := by
    rw [List.length_ofFn]; exact Read.inside h x
  rw [access _ _ hi,List.getElem_ofFn]
  exact assemble_eq _ (by simp)

def flatten {s k e : ℕ} (a : Store s) (b : Store k) (c : Store e) :=
  List.ofFn a ++ (List.ofFn b ++ List.ofFn c)

/-- Stage boundaries in `Core.coins` coincide with the three stage IDs
of the immutable byte store, with no reservation for Dec. -/
theorem stages {s k e : ℕ} {C : Core p}
    (hs : C.setup.coinCount = s*64) (hk : C.keyGen.coinCount = k*64)
    (he : C.enc.coinCount = e*64) (a : Store s) (b : Store k) (c : Store e) :
    (tape (flatten a b c)).length = C.tapeLength ∧
    C.coins (tape (flatten a b c)) =
      ⟨tape (List.ofFn a),tape (List.ofFn b),tape (List.ofFn c)⟩ := by
  constructor
  · rw [tape_size,flatten,List.length_append,List.length_append,
      List.length_ofFn,List.length_ofFn,List.length_ofFn,Core.tapeLength,hs,hk,he]
    omega
  · have h₁ : C.setup.coinCount = (tape (List.ofFn a)).length := by
      rw [hs,tape_size,List.length_ofFn]
    have h₂ : C.keyGen.coinCount = (tape (List.ofFn b)).length := by
      rw [hk,tape_size,List.length_ofFn]
    simp only [Core.coins,h₁,h₂,flatten,tape_append,List.take_left,List.drop_left]

theorem first_agree {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ i ∈ l, f i = g i) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons,List.findSome?_cons,h a (by simp),
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem uniform_at (l : List Packet) (j q : ℕ) (hj : j+128 ≤ l.length) :
    bounded (tape l) (j*64) q =
      (List.range 128).findSome? (fun i =>
        let x := (unsigned (l[j+i]?.getD (fun _ => 0))).val
        if x < 2^64 % q then none else some (x % q)) := by
  unfold bounded
  apply first_agree
  intro i hi
  have h : j+i < l.length := by have := List.mem_range.mp hi; omega
  rw [show j*64+64*i = (j+i)*64 by ring, access _ _ h,
    List.getElem?_eq_getElem h,Option.getD_some]
  simp only [unsigned,assemble_eq _ (show (List.ofFn l[j+i]).length ≤ 8 by simp)]

theorem decode_word (w : Packet) : Extension.word (bytesMSB (List.ofFn w)) = unsigned w := by
  apply Fin.ext
  simp only [Extension.word,unsigned,assemble_eq _ (show (List.ofFn w).length ≤ 8 by simp)]
  exact Nat.mod_eq_of_lt (by
    have h := ofMSB_lt (bytesMSB (List.ofFn w))
    rw [lengthBytes] at h
    exact h)

theorem triple (a b c : Packet) :
    Function.invFun FiniteSampler.triple.enc (tape [a,b,c]) =
      (unsigned a,unsigned b,unsigned c) := by
  rw [Extension.words_inv _ (by rw [tape_size]; rfl)]
  have h (x : Packet) (y : List Bool) :
      (bytesMSB (List.ofFn x) ++ y).take 64 = bytesMSB (List.ofFn x) ∧
      (bytesMSB (List.ofFn x) ++ y).drop 64 = y := by
    rw [← lengthBytes x,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  rw [Extension.words,tape_cons,tape_cons,tape_cons,(h _ _).1,(h _ _).2,
    (h _ _).1,(h _ _).2,show tape [] = [] by rfl,List.append_nil,
    decode_word,decode_word,decode_word]

theorem draw (t : Table) (a b c : Packet) :
    (FiniteSampler.one t).read (tape [a,b,c]) =
    CDT.Block.attempt t.bins 64 (unsigned a,unsigned b,unsigned c) := by
  rw [FiniteSampler.one]
  exact congrArg (CDT.Block.attempt t.bins 64) (triple a b c)

#print axioms stages
#print axioms indexed
#print axioms uniform_at
#print axioms draw
end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
