import SigabaNeoStd.GPU.PTX.Block.Trace
import SigabaNeoStd.GPU.PTX.Block.Independent
import SigabaNeoStd.Lattices.GPU.Run.Gather.Param
import SigabaNeoStd.Lattices.GPU.Decode.Gather

namespace SigabaNeo.Lattices.GPU.Gather
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

abbrev code := gather_kernel.body

def entryRegs (t : Id p) : SymRegs :=
  [(0,u t.1.val),(1,256),(2,u t.2.val),(3,0),(4,0),(5,1)]

abbrev LaneOf (P : Machine (Id p)) (t : Id p) (f : Data) :=
  Lane P t (Block.ro 1) P.init (results P.init 0 (fun _ : Fin 1 => p.output f))

structure Device (p : Param) (P : Machine (Id p)) (L : Layout) (f : Data) : Prop where
  codeEq : ∀ t, (P.env t).code = code
  window : ∀ t, (P.env t).window = 0
  start : ∀ t, Abs (P.env t).start 0 (entryRegs t)
  src : ∀ t, Native.Argument (P.env t) P.init 262144 768 (Native.words 96 (p.src L))
  dst : ∀ t, Native.Argument (P.env t) P.init 524288 768 (Native.words 96 (p.dst L))
  position : ∀ t, Native.Argument (P.env t) P.init 786432 8 (L.inAddrs 0)
  first : ∀ t, Native.Argument (P.env t) P.init 1048576 8 0
  stride : ∀ t, Native.Argument (P.env t) P.init 1310720 8 1
  count : ∀ t, Native.Argument (P.env t) P.init 1572864 8 p.count
  cols : ∀ t, Native.Argument (P.env t) P.init 1835008 8 p.count
  one : ∀ t, Native.Argument (P.env t) P.init 2097152 8 1
  rows : ∀ t, Native.Argument (P.env t) P.init 2359296 8 1
  degree : ∀ t, Native.Argument (P.env t) P.init 2621440 8 p.degree
  heap : ∀ t, Native.Heap (P.env t) P.init L (p.inputs f) p.sizes
  zero : ∀ j < 4, P.init (.heap 5 j) = .num 0

variable {scratch : Native.Scratch} {outs : Native.Outputs} {clear : Bool}

abbrev make (p : Param) (L : Layout) (f : Data) (scratch : Native.Scratch)
    (outs : Native.Outputs) (clear : Bool) :=
  Native.make (p.bind clear) p.gx 1 1 256 (p.inputs f) p.sizes L scratch outs

theorem plain : Native.Plain gather_kernel := ⟨rfl,rfl,rfl⟩

def vars : List Var :=
  [⟨"raw_matrix_column_gather_kernel_param_0",.param,262144,768,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_1",.param,524288,768,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_2",.param,786432,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_3",.param,1048576,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_4",.param,1310720,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_5",.param,1572864,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_6",.param,1835008,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_7",.param,2097152,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_8",.param,2359296,8,8,[]⟩,
   ⟨"raw_matrix_column_gather_kernel_param_9",.param,2621440,8,8,[]⟩]

set_option exponentiation.threshold 1024 in
private theorem parameters {a b i n d : ℕ} (ha : a < 256^(8*96))
    (hb : b < 256^(8*96)) (hi : i < 2^64) (hn : n < 2^64) (hd : d < 2^64) :
    ∀ v m, (v,m) ∈ vars.zip [a,b,i,0,1,n,n,1,1,d] → m < 256^v.size := by
  intro v m h
  simp only [vars,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha
  · exact hb
  all_goals first | assumption | decide

theorem admission (ok : Native.OK (p.inputs f) p.sizes L) :
    (make p L f scratch outs clear).Admits gather_kernel := by
  have len : ((p.bind clear).args L).length = gather_kernel.params.length := by
    rw [show gather_kernel.params = vars from rfl,Param.bind]
    simp only [vars,List.length_cons,List.length_nil]
  apply Native.admits (B := p.bind clear) plain p.dim ok len
  rw [show gather_kernel.params = vars from rfl]
  obtain ⟨_,size,_⟩ := ok.in_bounds 0
  exact parameters (Native.words_lt 96 (p.src L)) (Native.words_lt 96 (p.dst L))
    (by omega) (by have := p.limit;omega) (by have := p.gxMax;omega)

private theorem starts (t : Id p) :
    Abs (((make p L f scratch outs clear).prog gather_kernel).env t).start 0 (entryRegs t) := by
  have ht : t.1.val < p.gx.toNat := by simpa [Param.gx] using t.1.isLt
  have hx : t.1.val < 2^64 := by have := p.gx.toNat_lt;omega
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have e : u t.1.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt hx]
    conv_rhs => rw [← Nat.mod_eq_of_lt ht]
    rfl
  | 1 =>
    have e : (256 : UInt64) = v := Option.some.inj h
    rw [← e]
    rfl
  | 2 =>
    have e : u t.2.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt t.2.isLt]
    rfl
  | 3 =>
    have e : (0 : UInt64) = v := Option.some.inj h
    rw [← e]
    change some (t.1.val / p.gx.toNat % 1) = some 0
    exact congrArg some (Nat.mod_one _)
  | 4 =>
    have e : (0 : UInt64) = v := Option.some.inj h
    rw [← e]
    change some (t.1.val / (p.gx.toNat*1)) = some 0
    exact congrArg some (Nat.div_eq_of_lt (show t.1.val < p.gx.toNat * 1 by omega))
  | 5 =>
    have e : (1 : UInt64) = v := Option.some.inj h
    rw [← e]
    rfl
  | _+6 => cases h

theorem device (ok : Native.OK (p.inputs f) p.sizes L) :
    Device p ((make p L f scratch outs clear).prog gather_kernel) L f := by
  let ℓ := make p L f scratch outs clear
  have hs : (gather_kernel.vars ℓ.dyn).vars.filter (·.space == .param) = vars := rfl
  have adm : ℓ.Admits gather_kernel := admission ok
  refine ⟨fun _ => rfl,?_,starts,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ =>
    Native.heap plain ok adm _ _,fun j hj => Native.zero (d := gather_kernel) j hj⟩
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_0") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,
      show 262144+j < 262144+768 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_1") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬524288+j < 262144+768 by omega,
      show 524288+j < 524288+768 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_2") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬786432+j < 262144+768 by omega,
      show ¬786432+j < 524288+768 by omega,
      show 786432+j < 786432+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_3") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬1048576+j < 262144+768 by omega,
      show ¬1048576+j < 524288+768 by omega,
      show ¬1048576+j < 786432+8 by omega,
      show 1048576+j < 1048576+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_4") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬1310720+j < 262144+768 by omega,
      show ¬1310720+j < 524288+768 by omega,
      show ¬1310720+j < 786432+8 by omega,
      show ¬1310720+j < 1048576+8 by omega,
      show 1310720+j < 1310720+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_5") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬1572864+j < 262144+768 by omega,
      show ¬1572864+j < 524288+768 by omega,
      show ¬1572864+j < 786432+8 by omega,
      show ¬1572864+j < 1048576+8 by omega,
      show ¬1572864+j < 1310720+8 by omega,
      show 1572864+j < 1572864+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_6") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬1835008+j < 262144+768 by omega,
      show ¬1835008+j < 524288+768 by omega,
      show ¬1835008+j < 786432+8 by omega,
      show ¬1835008+j < 1048576+8 by omega,
      show ¬1835008+j < 1310720+8 by omega,
      show ¬1835008+j < 1572864+8 by omega,
      show 1835008+j < 1835008+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_7") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬2097152+j < 262144+768 by omega,
      show ¬2097152+j < 524288+768 by omega,
      show ¬2097152+j < 786432+8 by omega,
      show ¬2097152+j < 1048576+8 by omega,
      show ¬2097152+j < 1310720+8 by omega,
      show ¬2097152+j < 1572864+8 by omega,
      show ¬2097152+j < 1835008+8 by omega,
      show 2097152+j < 2097152+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_8") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬2359296+j < 262144+768 by omega,
      show ¬2359296+j < 524288+768 by omega,
      show ¬2359296+j < 786432+8 by omega,
      show ¬2359296+j < 1048576+8 by omega,
      show ¬2359296+j < 1310720+8 by omega,
      show ¬2359296+j < 1572864+8 by omega,
      show ¬2359296+j < 1835008+8 by omega,
      show ¬2359296+j < 2097152+8 by omega,
      show 2359296+j < 2359296+8 by omega]
  · intro t
    apply Native.argument (name := "raw_matrix_column_gather_kernel_param_9") (ℓ := ℓ)
      (d := gather_kernel) (c := t.1.val) (t := t.2.val) rfl
    intro j al hj ha hd
    unfold Vars.locate
    rw [hs]
    simp [vars,ha,hd,show ¬2621440+j < 262144+768 by omega,
      show ¬2621440+j < 524288+768 by omega,
      show ¬2621440+j < 786432+8 by omega,
      show ¬2621440+j < 1048576+8 by omega,
      show ¬2621440+j < 1310720+8 by omega,
      show ¬2621440+j < 1572864+8 by omega,
      show ¬2621440+j < 1835008+8 by omega,
      show ¬2621440+j < 2097152+8 by omega,
      show ¬2621440+j < 2359296+8 by omega,
      show 2621440+j < 2621440+8 by omega]

end SigabaNeo.Lattices.GPU.Gather
