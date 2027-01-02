import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Offers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Screening
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLayout

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.White Offers Screening
variable {C : Context} {r : C.Input} {p : Plan} {a : Round p} {i : ℕ}

def magnitude (v : U64 C) :=
  let x := ofWord v
  (mux (x.lt (lit (2^63))) x ((lit (2^64)).sub x)).low 192

theorem magnitude_eq {v : U64 C} {d : ℕ} (hv : (v.bits r).toNat = d) :
    ((magnitude v).bits r).toNat = Signed.magnitude d := by
  have h : Signed.magnitude d < 2^192 :=
    (Signed.magnitude_lt (hv ▸ (v.bits r).isLt)).trans (by decide)
  simp only [magnitude,bits_low,BitVec.toNat_ofNat,read_mux,test_lt,read_ofWord,hv,
    read_lit,read_sub,decide_eq_true_eq]
  exact Nat.mod_eq_of_lt h

def screen (p : Plan) (v : Ticket C) :=
  v.share (magnitude (value v)) fun t m ↦
    fast ((Gates.Shape.white p.exponent).operands m) (group t) (top t)

theorem fits (h : p.s.Valid) (a : Round p) (i : ℕ) :
    Double.PTX.Fits ((Gates.Shape.white p.exponent).argument (a.distance i)) :=
  ⟨a.distance_lt i,p.exponent,p.width h,rfl⟩

theorem bound (a : Round p) (i : ℕ) : (a.offer i).b ≤ 16 :=
  (Candidate.sample_bound ..).1

theorem screen_eq {v : Ticket C} (h : p.s.Valid) (hv : v.bits r = code (a.offer i)) :
    (screen p v).bits r = Gates.Binary.code (a.quick i) := by
  apply Word.share_eq
  intro D s t m ht' hm
  obtain ⟨hb,_,ht⟩ := fields (ht'.trans hv) (bound a i) (a.value_lt i)
  have mag := magnitude_eq (fields hv (bound a i) (a.value_lt i)).2.1
  have hk : p.exponent < 64 := (p.width h).trans_lt (by decide)
  exact fast_eq (Gates.Shape.operands_eq ((congrArg BitVec.toNat hm).trans mag) (fits h a i))
    (Double.PTX.white_eq hk (a.distance_lt i)) (Screen.whiteEnds hk (a.distance_lt i))
    hb (bound a i) ht

abbrev Buffer (p : Plan) (C : Context) := Word C (64*p.s.warpWords)
def bank (p : Plan) (w : Buffer p C) (j : ℕ) := block 64 w j

def contents (p : Plan) (k : ℕ) (t : WordTape) :=
  Unsigned.pack p.s.warpWords (fun j ↦ BitVec.ofFin (t (p.start k+j)))

theorem access {w : Buffer p C} {j : ℕ} (hw : w.bits r = contents p a.row a.tape)
    (hl : p.start a.row ≤ j) (hu : j < p.start a.row+p.s.warpWords) :
    ((bank p w (j-p.start a.row)).bits r).toNat = (a.tape j).val := by
  rw [bank,block_eq hw _ (by omega),Nat.add_sub_of_le hl]
  rfl

abbrev Card (C : Context) := Word C 97
def ticket (x : Card C) : Ticket C := Word.upper 95 2 x
def early (x : Card C) := Word.lower 95 2 x
def cardCode (a : Round p) (i : ℕ) := code (a.offer i) ++ Gates.Binary.code (a.quick i)

def draw (p : Plan) (index : ℕ) (w : Buffer p C) (i : ℕ) : Card C :=
  let pos := i+p.s.proposalWords*32*index
  let e := if p.s.proposalWords = 2 then bank p w (pos+32) else Word.constant 64 0
  let v := issue (lit 0) (p.s.sigma/2) (bank p w pos) e
  v.share (.constant 0 0) fun z _ ↦ z.cat (screen p z)

theorem draw_eq {w : Buffer p C} (h : p.s.Valid) (ha : a.Valid)
    (hw : w.bits r = contents p a.row a.tape) (hi : i < 32) :
    (draw p a.index w i).bits r = cardCode a i := by
  let pos := i+p.s.proposalWords*32*a.index
  have hl : p.start a.row ≤ a.pos i := by unfold Round.pos; omega
  have sub : a.pos i-p.start a.row = pos := by unfold Round.pos pos; omega
  have hs : p.reserve ≤ p.s.warpWords := by rw [p.rowSize]; omega
  have first : ((bank p w pos).bits r).toNat = a.word i := by
    rw [← sub]
    exact access (a:=a) hw hl ((ha.pos hi).1.trans_le (by omega))
  have extra : ((if p.s.proposalWords = 2 then bank p w (pos+32) else Word.constant 64 0).bits r).toNat =
      a.extra i := by
    rw [Round.extra]
    split
    · rename_i he
      rw [show pos+32=a.pos i+32-p.start a.row by omega]
      exact access (a:=a) hw (by omega) (((ha.pos hi).2 he).trans_le (by omega))
    · rw [Word.bits_constant]; rfl
  unfold draw
  apply Word.share_eq
  intro D s z _ hz _
  rw [issue_eq,read_lit,first,extra] at hz
  rw [Word.bits_cat,screen_eq (a:=a) (i:=i) h hz,hz]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
