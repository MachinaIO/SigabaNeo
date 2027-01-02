import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tape
import SigabaNeoStd.Circuit.IntegerWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Uniform

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Draw PtxSym
open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open Compiled.Uniform

variable {C : Context} {u : Buffers} {w : ℕ}

def start (s : Shape) (b : Bank) (t : Word C w) :=
  ((Ram.initial b).fill 6 s.bound 16 0).load t 0 s.keyWords

@[simp] theorem start_eq (s : Shape) (b : Bank) (t : Word C w) (r : C.Input) :
    Ram.read (start s b t) r = keyStart s b (Driver.bytes (t.bits r)) := by
  rw [start,Ram.read_load,Ram.read_fill,Ram.read_initial]; rfl

/-- One shared 65-bit record per secret coefficient, including exhaustion.
The original tape remains on the low pins for the tower-specific public draws. -/
def prepared (s : Shape) (b : Bank) (t : Word C w) :=
  let x := Tape.bank (start s b t)
  let secrets := Word.collectBlocks (fun i ↦
    draw x (width s) (secretStart s i) s.sampling.secretTrials) (s.m*s.cells)
  secrets.cat t

/-- The bank holds the result of a single bounded scan per secret
coefficient. The raw tape passes through as the low bits. -/
theorem prepared_work (s : Shape) (b : Bank) (t : Word C w) :
    (prepared s b t).net.schedule.count =
      (∑ i ∈ Finset.range (s.m*s.cells), (draw (Tape.bank (start s b t))
        (width s) (secretStart s i) s.sampling.secretTrials).net.schedule.count) +
        t.net.schedule.count := by
  rw [prepared,Word.cat_work,Word.collectBlocks_work]

def records (s : Shape) (τ : WordTape) :=
  Unsigned.pack (s.m*s.cells) (fun i ↦ BitVec.ofNat 65 (code (secret s τ i)))

def original (s : Shape) (b : Bank) (t : BitVec w) :=
  (keyStart s b (Driver.bytes t)).tape 0

theorem prepared_eq (s : Shape) (b : Bank) (t : Word C w) (r : C.Input) :
    (prepared s b t).bits r = records s (original s b (t.bits r)) ++ t.bits r := by
  rw [prepared,Word.bits_cat,records]
  congr 1
  apply collect_eq
  intro i _
  rw [draw_eq,Tape.read_bank,start_eq]
  rfl

abbrev Source (s : Shape) (C : Context) (w : ℕ) := Word C (65*(s.m*s.cells)+w)

def field (s : Shape) (z : Source s C w) (i : ℕ) := z.slice (w+65*i) 65

theorem field_eq {s : Shape} {z : Source s C w} {τ : WordTape} {t : BitVec w} {r : C.Input}
    (h : z.bits r = records s τ ++ t) (i : ℕ) (hi : i < s.m*s.cells) :
    (field s z i).bits r = BitVec.ofNat 65 (code (secret s τ i)) := by
  rw [field,Word.bits_slice,h,← blockAt_pack (fun j ↦ BitVec.ofNat 65 (code (secret s τ j))) i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blockAt,records,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    ite_eq_right (by omega : ¬ w+65*i+k < w),show w+65*i+k-w = 65*i+k by omega]

variable (q : Args)

def pair (x : Tape C) (z : Source q.s C w) (i : ℕ) : Word C (65+65) :=
  let pub := if i < q.publicCount then
      draw x q.m.p (q.publicIndex i*q.s.sampling.publicTrials) q.s.sampling.publicTrials
    else .constant 65 0
  pub.cat (field q.s z i)

/-- At a tower, reading a shared secret adds no gates to the public draw. -/
theorem pair_work (x : Tape C) (z : Source q.s C w) (i : ℕ) (h : z.net.schedule.count = 0) :
    (pair q x z i).net.schedule.count = if i < q.publicCount then
      (draw x q.m.p (q.publicIndex i*q.s.sampling.publicTrials)
        q.s.sampling.publicTrials).net.schedule.count else 0 := by
  rw [pair,Word.cat_work,field,Word.slice_work,h,Nat.add_zero]
  by_cases p : i < q.publicCount
  · rw [ite_eq_left p,ite_eq_left p]
  · rw [ite_eq_right p,ite_eq_right p,Word.constant_work]

def publicWord (z : Word C (65+65)) := Word.upper 65 65 z
def secretWord (z : Word C (65+65)) := Word.lower 65 65 z

def centeredWord (z : Word C (65+65)) : IntWire C :=
  ⟨value (secretWord z) q.s.sampling.radius,q.s.sampling.radius⟩

def residue (z : Word C (65+65)) (p : ℕ) := ((centeredWord q z).rem p).toNat

def edits (z : Word C (65+65)) (i : ℕ) : List (Write C) :=
  let first := if i < q.publicCount then
    [Write.mk 6 (q.s.row+8*q.publicIndex i) 8 (value (publicWord z) 0)] else []
  let scratch := if q.tower = 0 then
    [Write.mk 6 (q.s.secret 0+4*i) 4 (residue q z Shape.main),
     Write.mk 6 (q.s.secret 1+4*i) 4 (residue q z Shape.aux)] else []
  first ++ scratch ++ [⟨3,0+8*i,8,residue q z q.m.p⟩]

def report (z : Word C (65+65)) (i : ℕ) :=
  larger (if i < q.publicCount then bit (failed (publicWord z)) else lit 0)
    (if q.tower = 0 then bit (failed (secretWord z)) else lit 0)

theorem outputs {D : Context} {x : Tape C} {r : C.Input} {s : D.Input} {i : ℕ}
    {z : Word D (65+65)} {a : Source q.s C w}
    (hc : (field q.s a i).bits r = BitVec.ofNat 65 (code (secret q.s (x.read r) i)))
    (h : z.bits s = (pair q x a i).bits r) :
    (edits q z i).map (Write.edit s) = q.edits (x.read r) i ∧
    (report q z i).read s = q.report (x.read r) i := by
  rw [pair,Word.bits_cat] at h
  obtain ⟨hp,hs⟩ := Word.split_bits h
  rw [hc,secret] at hs
  have sec : (centeredWord q z).read s = centered q.s (x.read r) i := by
    simp only [centeredWord,IntWire.read,secretWord,value_eq hs,centered,secret]
  have res (p : ℕ) : (residue q z p).read s = residueOf p (centered q.s (x.read r) i) := by
    rw [residue,IntWire.read_toNat,IntWire.read_rem,sec]; rfl
  by_cases hi : i < q.publicCount
  · rw [ite_eq_left hi,draw_eq] at hp
    simp only [edits,Args.edits,Args.first,Args.pub,Args.scratch,Args.limb,Args.tmp,report,
      Args.report,Args.publicFlag,Args.secretFlag,ite_eq_left hi,larger_eq,publicWord,
      secretWord,read_bit,failed_eq hp,failed_eq hs,read_lit,apply_ite (fun a : NatWire D ↦ a.read s)]
    by_cases ht : q.tower = 0 <;> simp only [ht,ite_true,ite_false,
      List.append_nil,List.nil_append,List.cons_append,List.map_cons,
      List.map_nil,Write.edit,value_eq hp,res] <;> constructor <;> first | rfl | (simp only [Args.publicIndex,ht,publicDraw]; rfl)
  · simp only [edits,Args.edits,Args.first,Args.scratch,Args.limb,Args.tmp,report,
      Args.report,Args.publicFlag,Args.secretFlag,ite_eq_right hi,larger_eq,secretWord,
      read_bit,failed_eq hs,read_lit,apply_ite (fun a : NatWire D ↦ a.read s)]
    by_cases ht : q.tower = 0 <;> simp only [ht,ite_true,ite_false,
      List.append_nil,List.nil_append,List.cons_append,List.map_cons,
      List.map_nil,Write.edit,res] <;> constructor <;> first | rfl | trivial

def uniform (s : Shape) (u : Buffers) (b : Bank) (m : Modulus) (i : ℕ)
    (z : Source s C w) (x : Frame u C) : Frame u C :=
  let a := Key.args s u m i
  let t := Word.lower (65*(s.m*s.cells)) w z
  rows u x a.count (pair a (Tape.bank (start s b t)) z) fun y row ↦
    let status := worst (y.word 6 s.keyStatus 4) (fun j ↦ report a (row j) j) a.count
    Write.store u y a.count (fun j ↦ edits a (row j) j) [⟨6,s.keyStatus,4,status⟩]

theorem uniform_eq (s : Shape) (u : Buffers) (b : Bank) (m : Modulus) (i : ℕ)
    (z : Source s C w) (x : Frame u C) (r : C.Input) {k : BitVec w}
    (hz : z.bits r = records s (original s b k) ++ k) :
    view u ((uniform s u b m i z x).bits r) =
      Key.uniform s u (original s b k) m i (view u (x.bits r)) := by
  let t := Word.lower (65*(s.m*s.cells)) w z
  let a := Key.args s u m i
  let τ := Tape.bank (start s b t)
  let B := view u (x.bits r)
  let tape := original s b k
  apply rows_eq _ _ _ _ (fun v ↦ view u v = Key.uniform s u tape m i B)
  intro D d y row hy hr
  have ht : τ.read r = tape := by
    unfold τ t
    rw [Tape.read_bank,start_eq,(Word.split_bits hz).2]
    rfl
  have eq (j : ℕ) (hj : j < a.count) := outputs a
    (by rw [ht]; exact field_eq hz j hj) (hr j hj)
  have data : (Write.scatter y a.count (fun j ↦ edits a (row j) j)).read d =
      observe (Block.Word.scatter B.memory a.count (a.edits tape)) := by
    apply Write.scatter_eq (by rw [hy,observe_memory])
    intro j hj
    rw [← ht]
    exact (eq j hj).1
  have status := worst_congr (y.word 6 s.keyStatus 4) (fun j ↦ report a (row j) j)
    a.count d (B.word 6 s.keyStatus 4) (a.report tape)
    (by rw [Ram.read_word,hy]) (by intro j hj; rw [← ht]; exact (eq j hj).2)
  rw [Write.store_eq hy]
  apply save_eq
  unfold Key.uniformImage Block.Word.reported
  exact (Ram.put_eq data _ _ _ _).trans (by rw [status])

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyDraw
