import PE.ExpLUT.GPU.Circuit.Controller
import PE.ExpLUT.GPU.Circuit.Accept
import SigabaNeoStd.Circuit.Unsigned.Bind

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! NAND realization of the single box attempt. The sharing nodes keep
a single copy of the candidate, residual and shifted short part. The
acceptance test is evaluated once for the entire output word. -/

namespace Preimage
variable (p : Preimage) {C : Context}

abbrev Input (C : Context) := p.d.Bus p.Master C
abbrev MatrixInput (C : Context) := p.d.Bus p.Evaluated C
abbrev ShortWord (C : Context) := p.d.Bus p.Short C
abbrev Rows (C : Context) := p.d.Bus p.Row C
abbrev Result (C : Context) := p.d.Bus p.Key C

def residualNet (m : p.Input C) (f : p.MatrixInput C) (v : p.ShortWord C) : p.Rows C :=
  let mw := p.d.unpackNet m
  let fw := p.d.unpackNet f
  p.d.packNet fun i => p.d.subPoly (p.target p.nets mw i)
    (p.d.dot (p.matrix p.nets mw fw i) (p.d.unpackNet v))

theorem residualNet_eval (m : p.Input C) (f : p.MatrixInput C) (v : p.ShortWord C)
    (r : C.Input) {x : p.Proposal} (hv : v.bits r = p.d.pack x) :
    (p.residualNet m f v).bits r =
      p.d.pack (p.residual (p.d.unpack (m.bits r)) (p.d.unpack (f.bits r)) x) := by
  unfold residualNet
  apply p.d.packNet_eval
  intro i
  exact (p.target_eval (p.d.unpackNet_eval m r) i).sub
    (p.d.dot_eval (p.matrix_eval (p.d.unpackNet_eval m r) (p.d.unpackNet_eval f r) i)
      (p.d.read_packed hv))

def digitsNet (y : p.Rows C) (ij : p.Gadget) :=
  p.d.bitPoly (p.d.unpackNet y ij.1) ij.2.val

theorem digitsNet_eval {y : p.Rows C} {r : C.Input} {b : p.Residual}
    (hy : y.bits r = p.d.pack b) (ij : p.Gadget) :
    p.d.Encodes r (p.digitsNet y ij) (p.decompose b ij) :=
  p.d.bitPoly_eval (p.d.read_packed hy ij.1) _

def shiftedNet (m : p.Input C) (v : p.ShortWord C) (y : p.Rows C) : p.ShortWord C :=
  let vec := p.d.unpackNet v
  p.d.packNet fun c : p.Short =>
    match c with
    | .inl (i,w) => p.d.plusPoly (vec c) (p.d.dot
        (p.trap p.nets (p.d.unpackNet m) i w) (fun j => p.digitsNet y (i,j)))
    | .inr _ => vec c

theorem shiftedNet_eval (m : p.Input C) (v : p.ShortWord C) (y : p.Rows C) (r : C.Input)
    {x : p.Proposal} {b : p.Residual} (hv : v.bits r = p.d.pack x) (hy : y.bits r = p.d.pack b) :
    (p.shiftedNet m v y).bits r = p.d.pack (p.shifted (p.d.unpack (m.bits r)) x b) := by
  unfold shiftedNet
  apply p.d.packNet_eval
  rintro (⟨i,w⟩|t)
  · exact (p.d.read_packed hv (.inl (i,w))).plus
      (p.d.dot_eval (p.trap_eval (p.d.unpackNet_eval m r) i w)
        (fun c => p.digitsNet_eval hy (i,c)))
  · exact p.d.read_packed hv (.inr t)

def finishNet (x : p.ShortWord C) (y : p.Rows C) : p.Result C :=
  let v := p.d.unpackNet x
  Word.choose (p.d.accept v p.radius)
    (p.d.packNet (p.assemble v (p.digitsNet y)))
    (p.d.packNet (fun _ : p.Key => p.d.zeroPoly))

theorem finishNet_eval (x : p.ShortWord C) (y : p.Rows C) (r : C.Input)
    {a : p.Proposal} {b : p.Residual} (hx : x.bits r = p.d.pack a) (hy : y.bits r = p.d.pack b) :
    (p.finishNet x y).bits r = p.d.pack (p.finish a b) := by
  have hs : p.radius < p.d.q := by have := p.bound;have := p.inner; omega
  have h : (p.d.accept (p.d.unpackNet x) p.radius).test r = true ↔ a ∈ p.small :=
    p.d.accept_eval (p.d.read_packed hx) _ hs
  simp only [finishNet,Word.bits_choose,h,finish]
  split
  · apply p.d.packNet_eval
    rintro (⟨i,w|j⟩|t)
    · exact p.d.read_packed hx (.inl (i,w))
    · exact p.digitsNet_eval hy (i,j)
    · exact p.d.read_packed hx (.inr t)
  · exact p.d.packNet_eval (fun _ => p.d.zeroPoly_eval r)

def gates (m : p.Input C) (f : p.MatrixInput C) (t : Word C p.bits) : p.Result C :=
  let v := p.d.packNet (p.d.proposeNet (ι := p.Short) p.box t)
  v.shareThree m f fun u a b =>
    (p.residualNet a b u).shareThree u a fun y x c =>
      (p.shiftedNet c x y).share y fun z w => p.finishNet z w

theorem gates_eval (m : p.Input C) (f : p.MatrixInput C) (t : Word C p.bits) (r : C.Input) :
    (p.gates m f t).bits r = p.d.pack (p.attempt (p.d.unpack (m.bits r)) (p.d.unpack (f.bits r))
      (p.d.propose p.box (t.bits r).toFin)) := by
  unfold gates
  apply Word.shareThree_eq
  intro D s u a b hu ha hb
  have hv := hu.trans (p.d.packNet_eval
    (p.d.proposeNet_eval (ι := p.Short) p.positive p.bound t r))
  apply Word.shareThree_eq
  intro E q y x c hy hx hc
  have hr := hy.trans (p.residualNet_eval a b u s hv)
  rw [ha,hb] at hr
  apply Word.share_eq
  intro F w z j hz hj
  have h := hz.trans (p.shiftedNet_eval c x y q (hx.trans hv) hr)
  rw [hc,ha] at h
  exact p.finishNet_eval z j w h (hj.trans hr)

end Preimage

end AdvancedCryptography.ExpLUT.GPU
