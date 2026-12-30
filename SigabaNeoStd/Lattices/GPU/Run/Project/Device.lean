import SigabaNeoStd.Lattices.GPU.Run.Project.Local
import SigabaNeoStd.GPU.PTX.Block.Trace

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

variable {d : KDecoded} {scratch : Native.Scratch} {outs : Native.Outputs}

/-! The ABI of both template instances. Source and destination are
separate arrays of 64 by-value descriptors. -/

def name (w i : ℕ) :=
  "_Z34raw_modulus_conversion_rows_kernelI" ++ (if w = 4 then "j" else "m") ++
    "Ev13RawCrtSourcesS0_PK25ModulusConversionMetadatammmmb_param_" ++ toString i

def vars (w : ℕ) : List Var :=
  [⟨name w 0,.param,262144,3072,8,[]⟩,
   ⟨name w 1,.param,524288,3072,8,[]⟩,
   ⟨name w 2,.param,786432,8,8,[]⟩,
   ⟨name w 3,.param,1048576,8,8,[]⟩,
   ⟨name w 4,.param,1310720,8,8,[]⟩,
   ⟨name w 5,.param,1572864,8,8,[]⟩,
   ⟨name w 6,.param,1835008,8,8,[]⟩,
   ⟨name w 7,.param,2097152,1,1,[]⟩]

structure Image (w : ℕ) (d : KDecoded) : Prop extends Native.Plain d where
  hw : w = 4 ∨ w = 8
  params : d.params = vars w
  mapped : (d.vars 0).vars.filter (·.space == .param) = vars w
  privateMap : (d.vars 0).vars.filter (·.space == .local) =
    [⟨"__local_depot0",.local,2359296,192*w,16,[]⟩]
  regs : d.sregs = [.ctaid .x,.ntid .x,.tid .x]

def entryRegs (t : Id p) : SymRegs :=
  [(0,u t.1.val),(1,128),(2,u t.2.val)]

structure Device (p : Param) (w : ℕ) (d : KDecoded) (P : Machine (Id p))
    (L : Layout) (f : Data) : Prop where
  hw : w = 4 ∨ w = 8
  fits : p.Fits w
  codeEq : ∀ t, (P.env t).code = d.body
  window : ∀ t, (P.env t).window = 0
  start : ∀ t, Abs (P.env t).start 0 (entryRegs t)
  src : ∀ t, Native.Argument (P.env t) P.init 262144 (8*384) (Native.words 384 (p.batch w L false))
  dst : ∀ t, Native.Argument (P.env t) P.init 524288 (8*384) (Native.words 384 (p.batch w L true))
  table : ∀ t, Native.Argument (P.env t) P.init 786432 8 (L.inAddrs 1)
  cols : ∀ t, Native.Argument (P.env t) P.init 1048576 8 p.matrix.cols
  degree : ∀ t, Native.Argument (P.env t) P.init 1310720 8 p.degree
  count : ∀ t, Native.Argument (P.env t) P.init 1572864 8 p.count
  origin : ∀ t, Native.Argument (P.env t) P.init 1835008 8 0
  flag : ∀ t, Load (P.env t) (Block.ro 1) P.init (.sp .param) 1 2097152 0
  depot : ∀ t i al, i < 192*w → 16 % al = 0 → i % al = 0 →
    (P.env t).locate (.sp .local) al (2359296+i) = some (loc t i)
  privateSpace : ∀ (t : Id p) i, P.space (loc t i) = .local
  heap : ∀ t, Native.Heap (P.env t) P.init L (p.inputs w f) (p.sizes w)
  zero : ∀ j < 4, P.init (.heap 5 j) = .num 0

abbrev make (p : Param) (w : ℕ) (L : Layout) (f : Data)
    (scratch : Native.Scratch) (outs : Native.Outputs) :=
  Native.make (p.bind w) p.gx 1 1 128 (p.inputs w f) (p.sizes w) L scratch outs

set_option exponentiation.threshold 4096 in
private theorem parameters {a b x : ℕ} (ha : a < 256^(8*384)) (hb : b < 256^(8*384))
    (hx : x < 2^64) (p : Param) :
    ∀ v m, (v,m) ∈ (vars w).zip [a,b,x,p.matrix.cols,p.degree,p.count,0,0] →
      m < 256^v.size := by
  intro v m h
  simp only [vars,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha
  · exact hb
  · exact hx
  · exact p.clt.trans (by change 2^32 < 2^64;decide)
  · exact p.dlt.trans (by change 2^32 < 2^64;decide)
  · exact p.nlt.trans (by change 2^32 < 2^64;decide)
  · change 0 < 2^64;decide
  · change 0 < 256;decide

theorem admission (sig : Image w d) (ok : Native.OK (p.inputs w f) (p.sizes w) L) :
    (make p w L f scratch outs).Admits d := by
  have len : ((p.bind w).args L).length = d.params.length := by
    rw [sig.params,Param.bind]
    simp only [vars,List.length_cons,List.length_nil]
  apply Native.admits (B := p.bind w) sig.toPlain p.dim ok len
  rw [sig.params]
  obtain ⟨_,size,_⟩ := ok.in_bounds 1
  exact parameters (Native.words_lt _ _) (Native.words_lt _ _) (by omega) p

private theorem starts (sig : Image w d) (t : Id p) :
    Abs (((make p w L f scratch outs).prog d).env t).start 0 (entryRegs t) := by
  have ht : t.1.val < p.gx.toNat := by simpa using t.1.isLt
  have hx : t.1.val < 2^64 := by have := p.gx.toNat_lt;omega
  simp only [KLaunch.prog,KLaunch.env,sig.regs]
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have e : u t.1.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt hx]
    conv_rhs => rw [← Nat.mod_eq_of_lt ht]
    rfl
  | 1 =>
    have e : (128 : UInt64) = v := Option.some.inj h
    rw [← e]
    rfl
  | 2 =>
    have e : u t.2.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt t.2.isLt]
    rfl
  | _+3 => cases h

private theorem zeroByte {ℓ : KLaunch} {n : String} {c k a : ℕ}
    (find : ((d.params.zip ℓ.args).find? (·.1.name == n)).map Prod.snd = some 0)
    (hl : (ℓ.env d c k).locate (.sp .param) 1 a = some (.byte n none 0)) :
    Load (ℓ.env d c k) (Block.ro 1) (ℓ.init d) (.sp .param) 1 a 0 := by
  obtain ⟨⟨v,x⟩,he,h⟩ := Option.map_eq_some_iff.mp find
  change x = 0 at h
  have helem := elems (f := fun j => .byte n none j) hl (by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hl)
  apply Load.of_map helem (fun _ _ => trivial) (by decide)
  intro j hj
  obtain rfl : j = 0 := by omega
  simp [KLaunch.init,Loc.init,he,h]

theorem flagLoc {c k : ℕ} (sig : Image w d) :
    (d.vars 0).locate c k .param 1 2097152 = some (.byte (name w 7) none 0) := by
  generalize he : (2097152 : ℕ) = n
  simp [Vars.locate,sig.mapped,vars,
    show ¬n < 262144+3072 by omega,show ¬n < 524288+3072 by omega,
    show ¬n < 786432+8 by omega,show ¬n < 1048576+8 by omega,
    show ¬n < 1310720+8 by omega,show ¬n < 1572864+8 by omega,
    show ¬n < 1835008+8 by omega,show 2097152 ≤ n by omega,
    show n < 2097152+1 by omega,show n-2097152 = 0 by omega]

theorem device (sig : Image w d) (fits : p.Fits w) (ok : Native.OK (p.inputs w f) (p.sizes w) L) :
    Device p w d ((make p w L f scratch outs).prog d) L f := by
  let ℓ := make p w L f scratch outs
  have hs : (d.vars ℓ.dyn).vars.filter (·.space == .param) = vars w := sig.mapped
  have adm : ℓ.Admits d := admission sig ok
  refine ⟨sig.hw,fits,fun t => rfl,?_,starts sig,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ _ => rfl,fun _ => Native.heap sig.toPlain ok adm _ _,
    fun j hj => Native.zero (d := d) j hj⟩
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro t
    apply Native.argument (name := name w 0) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show 262144+j < 262144+3072 by omega]
  · intro t
    apply Native.argument (name := name w 1) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬524288+j < 262144+3072 by omega,
        show 524288+j < 524288+3072 by omega]
  · intro t
    apply Native.argument (name := name w 2) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬786432+j < 262144+3072 by omega,
        show ¬786432+j < 524288+3072 by omega,
        show 786432+j < 786432+8 by omega]
  · intro t
    apply Native.argument (name := name w 3) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬1048576+j < 262144+3072 by omega,
        show ¬1048576+j < 524288+3072 by omega,
        show ¬1048576+j < 786432+8 by omega,
        show 1048576+j < 1048576+8 by omega]
  · intro t
    apply Native.argument (name := name w 4) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬1310720+j < 262144+3072 by omega,
        show ¬1310720+j < 524288+3072 by omega,
        show ¬1310720+j < 786432+8 by omega,
        show ¬1310720+j < 1048576+8 by omega,
        show 1310720+j < 1310720+8 by omega]
  · intro t
    apply Native.argument (name := name w 5) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬1572864+j < 262144+3072 by omega,
        show ¬1572864+j < 524288+3072 by omega,
        show ¬1572864+j < 786432+8 by omega,
        show ¬1572864+j < 1048576+8 by omega,
        show ¬1572864+j < 1310720+8 by omega,
        show 1572864+j < 1572864+8 by omega]
  · intro t
    apply Native.argument (name := name w 6) (ℓ := ℓ)
      (d := d) (c := t.1.val) (t := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · intro j al hj ha hd
      unfold Vars.locate
      rw [hs]
      simp [vars,ha,hd,
        show ¬1835008+j < 262144+3072 by omega,
        show ¬1835008+j < 524288+3072 by omega,
        show ¬1835008+j < 786432+8 by omega,
        show ¬1835008+j < 1048576+8 by omega,
        show ¬1835008+j < 1310720+8 by omega,
        show ¬1835008+j < 1572864+8 by omega,
        show 1835008+j < 1835008+8 by omega]
  · intro t
    apply zeroByte (n := name w 7) (ℓ := ℓ) (d := d) (c := t.1.val) (k := t.2.val)
    · rw [sig.params]
      rcases sig.hw with rfl|rfl <;> rfl
    · exact flagLoc sig
  · intro t i al hi ha hd
    change (d.vars 0).locate t.1 t.2 .local al (2359296+i) = _
    simp [Vars.locate,sig.privateMap,loc,hi,ha,hd]

end SigabaNeo.Lattices.GPU.Project
