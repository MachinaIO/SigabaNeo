import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Calls

/-!
# The cost of the reduction: the handler

The exact work of the handler `Red.handle` that replaces an oracle node of the adversary, in the
reduction's circuit `rcircuit C A kA a`: at most `P · (1 + g)`, where `g` is the glue the adversary
pays for the oracle node and `P` is a polynomial in a bound `M` on the constants of the reduction
(`Red.work_handle`). The handler's references other than the adversary's regions move with no
loop of the adversary (`Red.refs_handle`).
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

/-! ### The buffers of the reduction -/

section Own

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

@[simp] theorem wB_x : (raw (rcircuit C A kA a)).widthOf "r.x" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_x : (raw (rcircuit C A kA a)).lengthOf "r.x" = .const (C.Nx) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_xl : (raw (rcircuit C A kA a)).widthOf "r.xl" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_xl : (raw (rcircuit C A kA a)).lengthOf "r.xl" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_A : (raw (rcircuit C A kA a)).widthOf "r.A" = .const (C.K) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_A : (raw (rcircuit C A kA a)).lengthOf "r.A" = .const (C.m * C.n) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_b : (raw (rcircuit C A kA a)).widthOf "r.b" = .const (C.K) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_b : (raw (rcircuit C A kA a)).lengthOf "r.b" = .const (C.m) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_pk : (raw (rcircuit C A kA a)).widthOf "r.pk" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_pk : (raw (rcircuit C A kA a)).lengthOf "r.pk" = .const (C.PK) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_bit : (raw (rcircuit C A kA a)).widthOf "r.bit" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_bit : (raw (rcircuit C A kA a)).lengthOf "r.bit" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_used : (raw (rcircuit C A kA a)).widthOf "r.used" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_used : (raw (rcircuit C A kA a)).lengthOf "r.used" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_keys : (raw (rcircuit C A kA a)).widthOf "r.keys" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_keys : (raw (rcircuit C A kA a)).lengthOf "r.keys" = .const (C.Q * C.L) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_lens : (raw (rcircuit C A kA a)).widthOf "r.lens" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_lens : (raw (rcircuit C A kA a)).lengthOf "r.lens" = .const (C.Q) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_vals : (raw (rcircuit C A kA a)).widthOf "r.vals" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_vals : (raw (rcircuit C A kA a)).lengthOf "r.vals" = .const (C.Q * C.V) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_cnt : (raw (rcircuit C A kA a)).widthOf "r.cnt" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_cnt : (raw (rcircuit C A kA a)).lengthOf "r.cnt" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_Vn : (raw (rcircuit C A kA a)).widthOf "r.Vn" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_Vn : (raw (rcircuit C A kA a)).lengthOf "r.Vn" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_PKn : (raw (rcircuit C A kA a)).widthOf "r.PKn" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_PKn : (raw (rcircuit C A kA a)).lengthOf "r.PKn" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_CTn : (raw (rcircuit C A kA a)).widthOf "r.CTn" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_CTn : (raw (rcircuit C A kA a)).lengthOf "r.CTn" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_zero : (raw (rcircuit C A kA a)).widthOf "r.zero" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_zero : (raw (rcircuit C A kA a)).lengthOf "r.zero" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_in : (raw (rcircuit C A kA a)).widthOf "r.in" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_in : (raw (rcircuit C A kA a)).lengthOf "r.in" = .const (C.κ) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_inl : (raw (rcircuit C A kA a)).widthOf "r.inl" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_inl : (raw (rcircuit C A kA a)).lengthOf "r.inl" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_il : (raw (rcircuit C A kA a)).widthOf "r.il" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_il : (raw (rcircuit C A kA a)).lengthOf "r.il" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_Z : (raw (rcircuit C A kA a)).widthOf "r.Z" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_Z : (raw (rcircuit C A kA a)).lengthOf "r.Z" = .const (C.Z) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_q : (raw (rcircuit C A kA a)).widthOf "r.q" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_q : (raw (rcircuit C A kA a)).lengthOf "r.q" = .const (C.L) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_k : (raw (rcircuit C A kA a)).widthOf "r.k" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_k : (raw (rcircuit C A kA a)).lengthOf "r.k" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_a : (raw (rcircuit C A kA a)).widthOf "r.a" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_a : (raw (rcircuit C A kA a)).lengthOf "r.a" = .const (C.Lans) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_al : (raw (rcircuit C A kA a)).widthOf "r.al" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_al : (raw (rcircuit C A kA a)).lengthOf "r.al" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_l : (raw (rcircuit C A kA a)).widthOf "r.l" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_l : (raw (rcircuit C A kA a)).lengthOf "r.l" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_j : (raw (rcircuit C A kA a)).widthOf "r.j" = .const (C.W) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_j : (raw (rcircuit C A kA a)).lengthOf "r.j" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_lt : (raw (rcircuit C A kA a)).widthOf "r.lt" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_lt : (raw (rcircuit C A kA a)).lengthOf "r.lt" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_eq : (raw (rcircuit C A kA a)).widthOf "r.eq" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_eq : (raw (rcircuit C A kA a)).lengthOf "r.eq" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_t : (raw (rcircuit C A kA a)).widthOf "r.t" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_t : (raw (rcircuit C A kA a)).lengthOf "r.t" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_hit : (raw (rcircuit C A kA a)).widthOf "r.hit" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_hit : (raw (rcircuit C A kA a)).lengthOf "r.hit" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_fd : (raw (rcircuit C A kA a)).widthOf "r.fd" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_fd : (raw (rcircuit C A kA a)).lengthOf "r.fd" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_y : (raw (rcircuit C A kA a)).widthOf "r.y" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_y : (raw (rcircuit C A kA a)).lengthOf "r.y" = .const (C.V) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_wr : (raw (rcircuit C A kA a)).widthOf "r.wr" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_wr : (raw (rcircuit C A kA a)).lengthOf "r.wr" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_ok : (raw (rcircuit C A kA a)).widthOf "r.ok" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_ok : (raw (rcircuit C A kA a)).lengthOf "r.ok" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_mu : (raw (rcircuit C A kA a)).widthOf "r.mu" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_mu : (raw (rcircuit C A kA a)).lengthOf "r.mu" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_r : (raw (rcircuit C A kA a)).widthOf "r.r" = .const (1) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_r : (raw (rcircuit C A kA a)).lengthOf "r.r" = .const (C.m) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_U : (raw (rcircuit C A kA a)).widthOf "r.U" = .const (C.K) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_U : (raw (rcircuit C A kA a)).lengthOf "r.U" = .const (C.n) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem wB_v : (raw (rcircuit C A kA a)).widthOf "r.v" = .const (C.K) := by
  simp [Implementation.widthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

@[simp] theorem lB_v : (raw (rcircuit C A kA a)).lengthOf "r.v" = .const (1) := by
  simp [Implementation.lengthOf, Implementation.buffer?, raw, rcircuit, ownBuffers, scratch, cbuf, Implementation.resolve]

end Own

/-! ### Lengths of the names of the reduction -/

@[simp] theorem s_a : "a".length = 1 := rfl
@[simp] theorem s_b : "b".length = 1 := rfl
@[simp] theorem s_empty : "empty".length = 5 := rfl
@[simp] theorem s_j : "j".length = 1 := rfl
@[simp] theorem s_l : "l".length = 1 := rfl
@[simp] theorem s_main : "main".length = 4 := rfl
@[simp] theorem s_r_A : "r.A".length = 3 := rfl
@[simp] theorem s_r_CTn : "r.CTn".length = 5 := rfl
@[simp] theorem s_r_PKn : "r.PKn".length = 5 := rfl
@[simp] theorem s_r_U : "r.U".length = 3 := rfl
@[simp] theorem s_r_Vn : "r.Vn".length = 4 := rfl
@[simp] theorem s_r_Z : "r.Z".length = 3 := rfl
@[simp] theorem s_r_a : "r.a".length = 3 := rfl
@[simp] theorem s_r_al : "r.al".length = 4 := rfl
@[simp] theorem s_r_b : "r.b".length = 3 := rfl
@[simp] theorem s_r_bit : "r.bit".length = 5 := rfl
@[simp] theorem s_r_cnt : "r.cnt".length = 5 := rfl
@[simp] theorem s_r_eq : "r.eq".length = 4 := rfl
@[simp] theorem s_r_fd : "r.fd".length = 4 := rfl
@[simp] theorem s_r_hit : "r.hit".length = 5 := rfl
@[simp] theorem s_r_il : "r.il".length = 4 := rfl
@[simp] theorem s_r_in : "r.in".length = 4 := rfl
@[simp] theorem s_r_inl : "r.inl".length = 5 := rfl
@[simp] theorem s_r_j : "r.j".length = 3 := rfl
@[simp] theorem s_r_k : "r.k".length = 3 := rfl
@[simp] theorem s_r_keys : "r.keys".length = 6 := rfl
@[simp] theorem s_r_l : "r.l".length = 3 := rfl
@[simp] theorem s_r_lens : "r.lens".length = 6 := rfl
@[simp] theorem s_r_lt : "r.lt".length = 4 := rfl
@[simp] theorem s_r_mu : "r.mu".length = 4 := rfl
@[simp] theorem s_r_ok : "r.ok".length = 4 := rfl
@[simp] theorem s_r_pk : "r.pk".length = 4 := rfl
@[simp] theorem s_r_q : "r.q".length = 3 := rfl
@[simp] theorem s_r_r : "r.r".length = 3 := rfl
@[simp] theorem s_r_t : "r.t".length = 3 := rfl
@[simp] theorem s_r_used : "r.used".length = 6 := rfl
@[simp] theorem s_r_v : "r.v".length = 3 := rfl
@[simp] theorem s_r_vals : "r.vals".length = 6 := rfl
@[simp] theorem s_r_wr : "r.wr".length = 4 := rfl
@[simp] theorem s_r_x : "r.x".length = 3 := rfl
@[simp] theorem s_r_xl : "r.xl".length = 4 := rfl
@[simp] theorem s_r_y : "r.y".length = 3 := rfl
@[simp] theorem s_r_zero : "r.zero".length = 6 := rfl
@[simp] theorem s_reduction : "reduction".length = 9 := rfl

end SigabaNeo.Lattices.PKE.Regev.Red
