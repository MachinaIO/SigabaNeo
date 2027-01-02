import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob

/-! # Reading the matrix view records and the reciprocal from parameter space -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform DoubleWord

set_option maxRecDepth 16384
set_option maxHeartbeats 6200000


structure Args (b : Plan) (d : Job) (c : b.Index) (e : Env Reg Loc) (M : Mem) : Prop where
  left : d.l.Reads e M (262144+b.field c)
  right : d.r.Reads e M (524288+b.field c)
  dst : d.o.Reads e M (786432+b.field c)
  extra : b.acc = true → d.a.Reads e M (1048576+b.field c)
  inner : Param e M 8 1310720 b.inner
  cols : Param e M 8 1572864 b.cols
  outCols : Param e M 8 1835008 b.cols
  rows : Param e M 8 2097152 b.rows
  n : Param e M 8 2359296 b.n
  offset : Param e M 8 2621440 b.offset
  acc : Param e M 1 2883584 b.acc.toNat
  transposed : Param e M 1 3145728 0
  lo : Param e M 8 (b.muBase c) (limbs (Barrett.reciprocal d.p)).1
  hi : Param e M 8 (b.muBase c+8) (limbs (Barrett.reciprocal d.p)).2

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

private theorem muArgs (u : Setup b d heap c)
    (win : Word.Window e M 3407872 256 8 b.mu) :
    Param e M 8 (b.muBase c) (limbs (Barrett.reciprocal d.p)).1 ∧
    Param e M 8 (b.muBase c+8) (limbs (Barrett.reciprocal d.p)).2 := by
  have := u.valid.z16 c
  have r := u.layout.reciprocal
  have top : Slice (Barrett.reciprocal d.p) 8 8 (limbs (Barrett.reciprocal d.p)).2 :=
    Nat.mod_eq_of_lt (hi_lt (Reciprocal.reciprocal_lt _))
  refine ⟨(r.start (w:=8) (by decide)).load win (by decide) (by decide) (by omega) (by omega),?_⟩
  rw [Plan.muBase,Nat.add_assoc]
  exact (r.field (by decide) top).load win (by decide) (by decide) (by omega) (by omega)

private def params := (raw_matrix_mul_kernel.vars 0).vars.filter (·.space == .param)

local macro "record_arg" i:num t:ident b:ident heap:ident same:ident : tactic =>
  `(tactic| (
    exact Word.window (ℓ:=($b).call $heap) (d:=raw_matrix_mul_kernel) (c:=($t).1) (t:=($t).2)
      (name:=raw_matrix_mul_kernel.params[$i].name) (pre:=params.take $i)
      (post:=params.drop ($i+1)) rfl (by decide) (fun j => $same _ ⟨_,j,rfl⟩)))

theorem Setup.args (u : Setup b d heap t.1)
    (same : ∀ l, Word.Param l → M l = (b.prog heap).init l) :
    Args b d t.1 ((b.prog heap).env t) M := by
  have pos := u.valid.z16 t.1
  have hi := u.valid.leftDims.2.trans (by decide : 2^32 < 2^64)
  have hc := u.valid.rightDims.1.trans (by decide : 2^32 < 2^64)
  have hr := u.valid.leftDims.1.trans (by decide : 2^32 < 2^64)
  have hn := u.valid.degree.2.trans (by decide : 2^32 < 2^64)
  have mu := muArgs u (M:=M) (e:=(b.prog heap).env t) (by record_arg 12 t b heap same)
  have addr : ((b.prog heap).env t).locate (.sp .param) =
      (raw_matrix_mul_kernel.vars 0).locate t.1 t.2 .param := rfl
  refine ⟨u.layout.left.read pos ?_,u.layout.right.read pos ?_,u.layout.dst.read pos ?_,
    fun acc => (u.layout.extra acc).read pos ?_,?_,?_,?_,?_,?_,?_,?_,?_,mu.1,mu.2⟩
  · record_arg 0 t b heap same
  · record_arg 1 t b heap same
  · record_arg 2 t b heap same
  · record_arg 3 t b heap same
  · exact Word.param (name:=raw_matrix_mul_kernel.params[4].name) (o:=0) (q:=b.inner)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hi)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[5].name) (o:=0) (q:=b.cols)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hc)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[6].name) (o:=0) (q:=b.cols)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hc)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[7].name) (o:=0) (q:=b.rows)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hr)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[8].name) (o:=0) (q:=b.n)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hn)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[9].name) (o:=0) (q:=b.offset)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt u.valid.offset64)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[10].name) (o:=0) (q:=b.acc.toNat)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by cases b.acc <;> decide)
  · exact Word.param (name:=raw_matrix_mul_kernel.params[11].name) (o:=0) (q:=0)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      rfl

theorem Setup.first (u : Setup b d heap t.1) :
    Args b d t.1 ((b.prog heap).env t) (b.prog heap).init := u.args (fun _ _ => rfl)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
