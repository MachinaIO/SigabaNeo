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

variable (q : Args)

def pair (x : Tape C) (i : ℕ) : Word C (65+65) :=
  let pub := if i < q.publicCount then
      draw x q.m.p (q.publicIndex i*q.s.sampling.publicTrials) q.s.sampling.publicTrials
    else .constant 65 0
  pub.cat (draw x (width q.s) (secretStart q.s i) q.s.sampling.secretTrials)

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
    {z : Word D (65+65)} (h : z.bits s = (pair q x i).bits r) :
    (edits q z i).map (Write.edit s) = q.edits (x.read r) i ∧
    (report q z i).read s = q.report (x.read r) i := by
  rw [pair,Word.bits_cat] at h
  obtain ⟨hp,hs⟩ := Word.split_bits h
  rw [draw_eq] at hs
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

def uniform (s : Shape) (u : Buffers) (b : Bank) (m : Modulus) (i w : ℕ) :
    Pass u w (fun t ↦ Key.uniform s u ((keyStart s b (Driver.bytes t)).tape 0) m i) where
  gates t x :=
    let a := Key.args s u m i
    rows u x a.count (pair a (Tape.bank (start s b t))) fun y z ↦
      let dst := Write.scatter y a.count fun j ↦ edits a (z j) j
      let status := worst (y.word 6 s.keyStatus 4) (fun j ↦ report a (z j) j) a.count
      freeze u (dst.put 6 s.keyStatus 4 status)
  correct t x r := by
    let a := Key.args s u m i
    let τ := Tape.bank (start s b t)
    let B := view u (x.bits r)
    let tape := (keyStart s b (Driver.bytes (t.bits r))).tape 0
    apply rows_eq _ _ _ _ (fun v ↦ view u v = Key.uniform s u tape m i B)
    intro D d y z hy hz
    have ht : τ.read r = tape := by unfold τ; rw [Tape.read_bank,start_eq]
    have eq (j : ℕ) (hj : j < a.count) := outputs a (hz j hj)
    have data : (Write.scatter y a.count (fun j ↦ edits a (z j) j)).read d =
        observe (Block.Word.scatter B.memory a.count (a.edits tape)) := by
      apply Write.scatter_eq (by rw [hy,observe_memory])
      intro j hj
      rw [← ht]
      exact (eq j hj).1
    have status := worst_congr (y.word 6 s.keyStatus 4) (fun j ↦ report a (z j) j)
      a.count d (B.word 6 s.keyStatus 4) (a.report tape)
      (by rw [Ram.read_word,hy]) (by intro j hj; rw [← ht]; exact (eq j hj).2)
    apply save_eq
    unfold Key.uniformImage Block.Word.reported
    exact (Ram.put_eq data _ _ _ _).trans (by rw [status])

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.KeyDraw
