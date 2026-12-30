import SigabaNeoStd.Lattices.GPU.Run.Concat.Batch
import SigabaNeoStd.Lattices.GPU.Decode.CopyBatch
import SigabaNeoStd.GPU.PTX.Block.Trace
import SigabaNeoStd.GPU.PTX.Block.Independent

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

abbrev code := copyBatch_kernel.body

def entryRegs (t : Id p) : SymRegs :=
  [(0,u (x t)),(1,256),(2,u t.2.val),(3,u (y t)),(4,u (z t))]

abbrev LaneOf (P : Machine (Id p)) (t : Id p) (f : Data) :=
  Lane P t (Block.ro 1) P.init (results P.init 0 (fun _ : Fin 1 => p.output f))

structure Device (p : Param) (P : Machine (Id p)) (L : Layout) (f : Data) : Prop where
  codeEq : ∀ t, (P.env t).code = code
  window : ∀ t, (P.env t).window = 0
  start : ∀ t, Abs (P.env t).start 0 (entryRegs t)
  batch : ∀ t, Native.Argument (P.env t) P.init 262144 (8*224) (Native.words 224 (p.batch L))
  degree : ∀ t, Native.Argument (P.env t) P.init 524288 8 p.degree
  offset : ∀ t, Native.Argument (P.env t) P.init 786432 8 0
  heap : ∀ t, Native.Heap (P.env t) P.init L (p.inputs f) p.sizes
  zero : ∀ j < 4, P.init (.heap 5 j) = .num 0

variable {scratch : Native.Scratch} {outs : Native.Outputs}

abbrev make (p : Param) (L : Layout) (f : Data) (scratch : Native.Scratch) (outs : Native.Outputs) :=
  Native.make p.bind p.gx p.gy p.gz 256 (p.inputs f) p.sizes L scratch outs

theorem plain : Native.Plain copyBatch_kernel := ⟨rfl,rfl,rfl⟩

def vars : List Var :=
  [⟨"raw_matrix_copy_batch_kernel_param_0",.param,262144,1792,8,[]⟩,
   ⟨"raw_matrix_copy_batch_kernel_param_1",.param,524288,8,8,[]⟩,
   ⟨"raw_matrix_copy_batch_kernel_param_2",.param,786432,8,8,[]⟩]

set_option exponentiation.threshold 4096 in
private theorem parameters {a n : ℕ} (ha : a < 256^(8*224)) (hn : n < 2^64) :
    ∀ v m, (v,m) ∈ copyBatch_kernel.params.zip [a,n,0] → m < 256^v.size := by
  rw [show copyBatch_kernel.params = vars from rfl]
  intro v m h
  simp only [vars,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha
  · exact hn
  · change 0 < 2^64;decide

theorem admission (ok : Native.OK (p.inputs f) p.sizes L) :
    (make p L f scratch outs).Admits copyBatch_kernel := by
  have len : (p.bind.args L).length = copyBatch_kernel.params.length := by
    rw [show copyBatch_kernel.params = vars from rfl,Param.bind]
    simp only [vars,List.length_cons,List.length_nil]
  have hd : p.degree < 2^64 := by have := p.gxMax;omega
  exact Native.admits (B := p.bind) plain p.dim ok len
    (parameters (Native.words_lt 224 (p.batch L)) hd)

private theorem starts (t : Id p) :
    Abs (((make p L f scratch outs).prog copyBatch_kernel).env t).start 0 (entryRegs t) := by
  have hx : x t < 2^64 := by have := xlt t;have := p.gx.toNat_lt;omega
  have hy : y t < 2^64 := by have := ylt t;have := p.gy.toNat_lt;omega
  have hz : z t < 2^64 := by have := zlt t;have := p.gz.toNat_lt;omega
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have e : u (x t) = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt hx]
    rfl
  | 1 =>
    have e : (256 : UInt64) = v := Option.some.inj h
    rw [← e]
    rfl
  | 2 =>
    have e : u t.2.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt (by omega),← Nat.mod_eq_of_lt t.2.isLt]
    rfl
  | 3 =>
    have e : u (y t) = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt hy]
    rfl
  | 4 =>
    have e : u (z t) = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt hz]
    rfl
  | _+5 => cases h

theorem device (ok : Native.OK (p.inputs f) p.sizes L) :
    Device p ((make p L f scratch outs).prog copyBatch_kernel) L f := by
  let ℓ := make p L f scratch outs
  have hs : (copyBatch_kernel.vars ℓ.dyn).vars.filter (·.space == .param) = vars := rfl
  have adm : ℓ.Admits copyBatch_kernel := admission ok
  refine ⟨fun t => rfl,?_,starts,?_,?_,?_,fun _ =>
    Native.heap plain ok adm _ _,fun j hj => Native.zero (d := copyBatch_kernel) j hj⟩
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro t
    apply Native.argument (name := "raw_matrix_copy_batch_kernel_param_0") (ℓ := ℓ)
      (d := copyBatch_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show 262144+j < 262144+1792 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_copy_batch_kernel_param_1") (ℓ := ℓ)
      (d := copyBatch_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬524288+j < 262144+1792 by omega,
      show 524288+j < 524296 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_copy_batch_kernel_param_2") (ℓ := ℓ)
      (d := copyBatch_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬786432+j < 262144+1792 by omega,
      show ¬786432+j < 524288+8 by omega,show 786432+j < 786440 by omega]

end SigabaNeo.Lattices.GPU.Concat
