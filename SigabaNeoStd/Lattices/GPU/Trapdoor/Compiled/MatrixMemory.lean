import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixArgs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixAddress

/-! # Loading matrix operands, including arbitrary resident key words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

theorem useParam {w a z v : ℕ} (ld : Param e M w a v) (ok : ∀ l, Word.Param l → R l)
    (eq : z = a) : Load e R M (.sp .param) w z v := by
  rw [eq]
  exact Word.load_param ld ok []

theorem readAt {w a z v u : ℕ} (ld : Load e R M .generic u a v)
    (width : u = w) (eq : z = a) : Load e R M .generic w z v := by rwa [← width,eq]

theorem Entry.read {x : Entry} {v : View} {r a : ℕ}
    (u : Setup b d heap t.1) (sz : v.w = 4 ∨ v.w = 8)
    (loc : x.placed heap v r a i) (present : x.present M v.w)
    (ok : ∀ l, x.bytes v.w l → R l) :
    Load ((b.prog heap).env t) R M .generic v.w (v.ptr r a i) x.value := by
  unfold placed at loc
  have atByte := Region.generic (ℓ:=b.call heap) loc u.placed u.adm ordinary rfl t.1 t.2 (by omega) (i:=0) (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at atByte
  exact Word.At.load present atByte ok

theorem Setup.x (u : Setup b d heap t.1) (hi : i < b.extent t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Load (P.env t) (d.input b t.1) P.init .generic d.l.w
      (d.l.ptr (b.row t.1) j (b.coeff t.1 i)) (d.x i j).value :=
  Entry.read u u.layout.left.size (u.layout.x i hi j hj) (u.data.x i hi j hj)
    (fun _ a => .inr ⟨i,hi,.inl ⟨j,hj,.inl a⟩⟩)

theorem Setup.y (u : Setup b d heap t.1) (hi : i < b.extent t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Load (P.env t) (d.input b t.1) P.init .generic d.r.w
      (d.r.ptr j (b.col t.1) (b.coeff t.1 i)) (d.y i j).value :=
  Entry.read u u.layout.right.size (u.layout.y i hi j hj) (u.data.y i hi j hj)
    (fun _ a => .inr ⟨i,hi,.inl ⟨j,hj,.inr a⟩⟩)

theorem Entry.lt {v : Entry} {w : ℕ} (x : v.present M w) (sz : w = 4 ∨ w = 8) :
    v.value < 2^64 := x.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Setup.x64 (u : Setup b d heap c) (hi : i < b.extent c) (hj : j < b.inner) :
    (d.x i j).value < 2^64 := Entry.lt (u.data.x i hi j hj) u.layout.left.size
theorem Setup.y64 (u : Setup b d heap c) (hi : i < b.extent c) (hj : j < b.inner) :
    (d.y i j).value < 2^64 := Entry.lt (u.data.y i hi j hj) u.layout.right.size


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
