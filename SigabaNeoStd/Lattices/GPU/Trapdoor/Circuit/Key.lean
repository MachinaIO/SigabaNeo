import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.KeyBasis
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Prepare

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store
variable {s : Shape} {C : Context} {n : ℕ}

def encode (n : ℕ) (x : Ram C) (st attempts rounds : NatWire C) :=
  (((rounds.low 64).cat (attempts.low 32)).cat (st.low 32)).cat (x.raw 6 0 n)

theorem encode_eq (x : Ram C) (st attempts rounds : NatWire C) (r : C.Input) :
    (encode n x st attempts rounds).bits r = Driver.Result.encode
      ⟨(x.read r).raw 6 n,BitVec.ofNat 32 (st.read r),BitVec.ofNat 32 (attempts.read r),
        BitVec.ofNat 64 (rounds.read r)⟩ := by
  rw [encode,Word.bits_cat,Word.bits_cat,Word.bits_cat,bits_low,bits_low,bits_low,Ram.raw_zero]
  rfl

namespace KeyPlan
variable (u : Buffers) (b : Bank) (v : s.Valid)

def prepare (n : ℕ) (v : s.Valid) : Pass u n (fun z B ↦
    let A := Key.root s u s.upper 1 B
    let D := s.basis.zipIdx.foldl
      (fun x e ↦ Key.prepareOne s u (KeyDraw.original s b z) e.1 e.2 x) A
    let F := (Key.forward s).apply u D
    let G := (Key.gramProduct s).apply u F
    let H := Key.identity s u G
    let I := (Key.inverse s).apply u H
    let J := Key.norm s u I
    (Key.restore s).apply u J) :=
  (Pass.lift n (root s u s.upper 1)).chain (towers u b n v)
    |>.chain (Pass.lift n (Ntt.transform (Key.forward s) u v))
    |>.chain (Pass.lift n (Matrix.multiply (Key.gramProduct s) u))
    |>.chain (Pass.lift n (Gram.identity s u))
    |>.chain (Pass.lift n (Ntt.transform (Key.inverse s) u v))
    |>.chain (Pass.lift n (Gram.norm s u))
    |>.chain (Pass.lift n (Ntt.transform (Key.restore s) u v))

def schedule (v : s.Valid) (t : Word C n) :=
  let x := KeyDraw.start s b t
  t.share (roots s u s.lower 0 x) (prepare u b n v).gates

theorem schedule_eq (v : s.Valid) (t : Word C n) (r : C.Input) :
    view u ((schedule u b v t).bits r) =
      let B := keyStart s b (Driver.bytes (t.bits r))
      Key.prepare s u (B.tape 0) B := by
  let B := keyStart s b (Driver.bytes (t.bits r))
  apply shared _ _ _ _ (fun z ↦ view u z = Key.prepare s u (B.tape 0) B)
  intro D d a x ha hx
  rw [(prepare u b n v).correct,ha,hx,roots_eq,KeyDraw.start_eq]
  rfl

/-- Only the four status bytes can be masked by the host. -/
def maskStatus (s : Shape) (x : Ram C) (f : Flag C) : Ram C := fun k j ↦
  if k = 6 ∧ s.keyStatus ≤ j ∧ j < s.keyStatus+4 then
    Word.choose f (.constant 8 255) (x k j) else x k j

theorem mask_eq (s : Shape) (x : Ram C) (f : Flag C) (r : C.Input) :
    (maskStatus s x f).read r =
      if f.test r then (x.read r).fill 6 s.keyStatus 4 255 else x.read r := by
  funext k j
  apply Fin.ext
  by_cases p : k = 6 ∧ s.keyStatus ≤ j ∧ j < s.keyStatus+4
  · cases e : f.test r <;>
      simp only [Ram.read,maskStatus,ite_eq_left p,Word.bits_choose,e,Word.bits_constant,
        Bool.false_eq_true,ite_false,ite_true,Bank.fill]; rfl
  · cases e : f.test r <;>
      simp only [Ram.read,maskStatus,ite_eq_right p,Bool.false_eq_true,ite_false,ite_true,Bank.fill]

def report (s : Shape) (x : Ram C) :=
  let y := x.fill 4 0 (8*s.keyWords) 255
  let st := y.word 6 s.keyStatus 4
  encode s.keyBytes (maskStatus s y (st.eq (lit (2^16)))) st (lit 0) (lit 0)

theorem report_eq (s : Shape) (x : Ram C) (r : C.Input) :
    (report s x).bits r = (Key.report s (x.read r)).encode := by
  simp only [report,encode_eq,mask_eq,NatWire.test_eq,read_lit,Ram.read_word,Ram.read_fill,
    decide_eq_true_eq]
  rfl

def generate (v : s.Valid) (t : Word C n) : Word C (128+8*s.keyBytes) :=
  (schedule u b v t).share (.constant 0 0) fun y _ ↦ report s (wires u y)

theorem generate_eq (v : s.Valid) (t : Word C n) (r : C.Input) :
    (generate u b v t).bits r = (Key.generate s u b (Driver.bytes (t.bits r))).encode := by
  apply Word.share_eq
  intro D d y _ hy _
  rw [report_eq,read_wires,hy,schedule_eq]
  rfl

end KeyPlan

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
