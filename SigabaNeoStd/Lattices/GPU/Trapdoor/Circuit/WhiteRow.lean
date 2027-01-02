import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.WhiteStep
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tape

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.White Compiled.Ballot
variable {C : Context} {r : C.Input} {p : Plan} {a : Round p} {n : ℕ}

abbrev Row (C : Context) := Word C (1+64*128)
def result (t : Round.Result) :=
  BitVec.ofNat 1 t.status ++ Unsigned.pack 128 (fun j ↦ BitVec.ofNat 64 (t.atSlot j))

def blank (status : ℕ) : Row C :=
  (Word.constant 1 status).cat (Word.collectBlocks (fun _ ↦ Word.constant 64 0) 128)

theorem blank_eq (s : ℕ) (r : C.Input) :
    (blank s).bits r = result ⟨s,fun _ ↦ 0⟩ := by
  rw [blank,Word.bits_cat,Word.bits_constant,result]
  exact congrArg _ (collect_eq _ _ _ fun _ _ ↦ Word.bits_constant ..)

def spent (x : Step C) := Word.upper 33 (8+64*128) x
def batch (x : Step C) := Word.lower 33 (8+64*128) x
def count (x : Batch C) := Word.upper 8 (64*128) x
def data (x : Batch C) := Word.lower 8 (64*128) x
def status (x : Row C) := Word.upper 1 (64*128) x
def items (x : Row C) := Word.lower 1 (64*128) x

/-- Insert a ballot ahead of the suffix. A single wire bundle supplies
all 128 selections, even when the remaining rounds are expensive. -/
def insertBatch (x : Batch C) (tail : Row C) : Row C :=
  x.share tail fun b y ↦
    (status y).cat (Word.collectBlocks (fun i ↦
      Word.choose ((lit i).lt (ofWord (count b)))
        (block 64 (data b) i) (block 64 (items y) i)) 128)

theorem count_eq {x : Batch C} (ha : a.Valid) (hx : x.bits r = batchCode a) :
    ((count x).bits r).toNat = a.count := by
  rw [count,(Word.split_bits (m:=8) (n:=64*128) hx).1,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ha.count.2.trans_lt (by decide))]

theorem insertBatch_eq {x : Batch C} {tail : Row C} {t : Round.Result}
    (ha : a.Valid) (hx : x.bits r = batchCode a) (ht : tail.bits r = result t) :
    (insertBatch x tail).bits r = result (a.put t) := by
  unfold insertBatch
  apply Word.share_eq
  intro D s b y hb hy
  rw [hx] at hb
  rw [ht] at hy
  have pred := count_eq ha hb
  have d := (Word.split_bits (m:=8) (n:=64*128) hb).2
  obtain ⟨l,m⟩ := Word.split_bits (m:=1) (n:=64*128) hy
  rw [Word.bits_cat,status,l,result]
  apply congrArg (fun z ↦ BitVec.ofNat 1 t.status ++ z)
  apply collect_eq
  intro i hi
  simp only [Word.bits_choose,test_lt,read_lit,read_ofWord,pred,decide_eq_true_eq,
    data,items,block_eq d _ hi,block_eq m _ hi,Round.put,routed]
  split <;> rfl

/-- Publicly bounded rounds. The only recursive call computes the yet
unfilled suffix. A tie overflow returns a cleared suffix with status 1. -/
def run (p : Plan) (k : ℕ) : ℕ → {C : Context} → ℕ → Buffer p C →
    Word C 33 → Word C 8 → Row C
  | 0,_,_,_,_,_ => blank 1
  | n+1,_,idx,w,u,m =>
    (step p idx w u m).share w fun x z ↦
      let b := batch x
      let next := run p k n (idx+1) z (spent x) (count b)
      let tail := Word.choose ((ofWord (count b)).lt (lit (p.need k))) next (blank 0)
      Word.choose ((lit p.s.sampling.whiteTies).lt (ofWord (spent x)))
        (blank 1) (insertBatch b tail)

theorem run_eq {w : Buffer p C} {used : Word C 33} {made : Word C 8}
    (h : p.s.Valid) (hw : w.bits r = contents p a.row a.tape)
    (hu : (used.bits r).toNat = a.used) (hm : (made.bits r).toNat = a.made)
    (hk : a.row*128 < p.s.coords) (ht : a.used ≤ p.s.sampling.whiteTies)
    (hb : a.made < p.need a.row) (hn : a.index+n ≤ p.s.sampling.whiteRounds) :
    (run p a.row n a.index w used made).bits r = result (Round.run n a) := by
  induction n generalizing a C with
  | zero => exact blank_eq 1 r
  | succ n ih =>
    have ha : a.Valid := ⟨hk,by omega,ht,hb⟩
    have bound : a.spent < 2^33 := by
      have := p.ties h
      have := rank_le a.ties 32
      unfold Round.spent
      omega
    rw [run,Round.run]
    apply Word.share_eq
    intro D s x z hx hz
    rw [step_eq h ha hw hu hm] at hx
    obtain ⟨paid,values⟩ := Word.split_bits (m:=33) (n:=8+64*128) hx
    have u : ((spent x).bits s).toNat = a.spent := by
      rw [spent,paid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    simp only [Word.bits_choose,test_lt,read_lit,read_ofWord,u,decide_eq_true_eq]
    by_cases ov : p.s.sampling.whiteTies < a.spent
    · rw [ite_eq_left ov,ite_eq_left ov]; exact blank_eq 1 s
    rw [ite_eq_right ov,ite_eq_right ov]
    rw [ite_eq_right ov] at values
    apply insertBatch_eq ha values
    have c := count_eq ha values
    simp only [Word.bits_choose,test_lt,read_lit,read_ofWord,batch,c,decide_eq_true_eq]
    rcases lt_or_ge a.count (p.need a.row) with more|done
    · rw [ite_eq_left more,ite_eq_right (not_le.mpr more)]
      exact ih (a:=a.next) (hz.trans hw) u c hk (not_lt.mp ov) more
        (by simp only [Round.next]; omega)
    · rw [ite_eq_right (not_lt.mpr done),ite_eq_left done]
      exact blank_eq 0 s

def row (p : Plan) (t : Tape C) (k : ℕ) :=
  let w := Word.collectBlocks (fun j ↦ t (p.start k+j)) p.s.warpWords
  run p k p.s.sampling.whiteRounds 0 w (.constant _ 0) (.constant _ 0)

theorem row_eq (p : Plan) (t : Tape C) (k : ℕ) (r : C.Input)
    (h : p.s.Valid) (hk : k < p.s.warps) :
    (row p t k).bits r = result (p.row (Tape.read t r) k) := by
  have act := (p.active k).mpr hk
  apply run_eq (a:=p.initial (Tape.read t r) k) h
  · exact collect_eq _ _ _ fun _ _ ↦ rfl
  · rw [Word.bits_constant]; rfl
  · rw [Word.bits_constant]; rfl
  · exact act
  · exact Nat.zero_le _
  · simp only [Plan.initial,Plan.need]; omega
  · simp only [Plan.initial,zero_add,le_refl]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
