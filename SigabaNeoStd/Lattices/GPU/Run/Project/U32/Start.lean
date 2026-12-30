import SigabaNeoStd.Lattices.GPU.Run.Project.Common
import SigabaNeoStd.Lattices.GPU.Decode.Project32

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


abbrev code := project32_kernel.body
abbrev Narrow (p : Param) := Device p 4 project32_kernel

theorem image : Image 4 project32_kernel :=
  ⟨⟨rfl,rfl,rfl⟩,.inl rfl,rfl,rfl,rfl,rfl⟩

def common (p : Param) (L : Layout) : SymRegs :=
  [(4,262144),(5,524288),(7,u p.matrix.cols),(8,u p.degree),
   (11,u (L.inAddrs 1)),(12,2359296),(13,2359552)]

def guardRegs (t : Id p) (L : Layout) : SymRegs :=
  (22,if p.count ≤ idx t then 1 else 0)::(21,u (idx t))::common p L

def byCols (t : Id p) (L : Layout) : SymRegs :=
  (36,1)::(32,u p.source)::(31,u (coeff t))::(26,u (idx t/p.degree))::common p L

def srcRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  [(43,u j),(42,u (col t)),(37,u (row t))] ++ byCols t L

theorem boot (D : Narrow p P L f) (t : Id p) :
    ∃ a, First P t 4 f (P.env t).start a blank ∧ Abs a 20 (guardRegs t L) := by
  have hx : t.1.val < 2^32 := by
    have h : t.1.val < p.gx.toNat := by simpa using t.1.isLt
    exact h.trans p.gx.toNat_lt
  have hd := p.dlt
  have hc := p.clt
  have hn := p.nlt
  obtain ⟨_,addr,_⟩ := (D.heap t).ok.in_bounds 1
  have ek : wide (u t.1.val) 128 + low32 (u t.2.val) + u 0 = u (idx t) := by
    rw [show u 0 = 0 from rfl,UInt64.add_zero,low32_ofNat (by omega),
      wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hx,← UInt64.ofNat_add]
    rfl
  have flag : (if (u p.count).toNat ≤
      (wide (u t.1.val) 128 + low32 (u t.2.val) + u 0).toNat then (1 : UInt64) else 0) =
      (if p.count ≤ idx t then 1 else 0) := by
    rw [ek,toNat_ofNat_lt (by omega),toNat_ofNat_lt (ilt t)]
  exact straight (D.start t) (D.codeEq t) (D.window t) 20
    [u (L.inAddrs 1),u p.matrix.cols,u p.degree,u p.count,u 0] (guardRegs t L) rfl
    ⟨(D.table t).scalar (by omega),(D.cols t).scalar (by omega),(D.degree t).scalar (by omega),
     (D.count t).scalar (by omega),(D.origin t).scalar (by decide),congrArg some flag,
     congrArg some ek,by live⟩

theorem degree (D : Narrow p P L f) (ha : Active t) (h : Abs s 20 (guardRegs t L)) :
    ∃ a, First P t 4 f s a blank ∧ Abs a 39 (byCols t L) := by
  have hd := p.dlt
  have hi : idx t < 2^32 := Nat.lt_trans ha p.nlt
  have hp : idx t/p.degree < 2^32 := (Nat.div_le_self _ _).trans_lt hi
  have hr : (u p.degree).toNat = p.degree := toNat_ofNat_lt (by omega)
  have hs : (u (idx t)).toNat = idx t := toNat_ofNat_lt (ilt t)
  have pos := p.hd
  let before : SymRegs := (25,1)::guardRegs t L
  let args : SymRegs := (28,u (idx t))::(27,u p.degree)::common p L ++ [(21,u (idx t))]
  have mask : (if (u (idx t) ||| u p.degree) &&& 18446744069414584320 = 0
      then (1:UInt64) else 0) = 1 := ite_eq_left (high hi hd)
  have ok : (if p.count ≤ idx t then (1:UInt64) else 0) = 0 :=
    ite_eq_right (Nat.not_le.mpr ha)
  obtain ⟨a,r₀,h₀⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h (D.codeEq t) (D.window t) 4 [] before rfl
    ⟨congrArg some ok,congrArg some mask,by live⟩
  obtain ⟨b,r₁,h₁⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₀ (D.codeEq t) (p := 25) (dest := 27) (v := 1) rfl rfl (by decide)
  obtain ⟨c,r₂,h₂⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₁ (D.codeEq t) (D.window t) 2 [] args rfl
    ⟨congrArg some (low32_ofNat hi),congrArg some (low32_ofNat hd),by live⟩
  obtain ⟨a',r₃,h₃⟩ := unsigned (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₂ (D.codeEq t) true 32 29 28 27 (u (idx t)) (u p.degree) rfl rfl rfl
    (by omega) (by omega) (by omega)
  have div := div_word hi hd
  have rem : u (idx t) - low32 (u (idx t) / u p.degree)*u p.degree = u (coeff t) :=
    by rw [div,Raw.rem_word];rfl
  have nonzero := eq_zero p.src.1 (by have := p.src.2;omega)
  have mask' : (if (low32 (u (idx t)/u p.degree) ||| u p.matrix.cols) &&&
      18446744069414584320 = 0 then (1:UInt64) else 0) = 1 := by
    rw [div,ite_eq_left (high hp p.clt)]
  obtain ⟨b',r₄,h₄⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₃ (D.codeEq t) (D.window t) 9 [u p.source] (byCols t L) rfl
    ⟨table_length D t false,congrArg some nonzero,congrArg some mask',rfl,
     congrArg some rem,congrArg some div,by live⟩
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before r₄))),h₄⟩

theorem columns (D : Narrow p P L f) (ha : Active t) (h : Abs s 39 (byCols t L)) :
    ∃ a, First P t 4 f s a blank ∧ Abs a 49 (srcRegs t L 0) := by
  have hp : idx t/p.degree < 2^32 := (Nat.div_le_self _ _).trans_lt (Nat.lt_trans ha p.nlt)
  have hc := p.clt
  have hr : (u (idx t/p.degree)).toNat = idx t/p.degree := toNat_ofNat_lt (by omega)
  have hs : (u p.matrix.cols).toNat = p.matrix.cols := toNat_ofNat_lt (by omega)
  have pos := p.cols
  let args : SymRegs := (39,u (idx t/p.degree))::(38,u p.matrix.cols)::byCols t L
  obtain ⟨a,r₁,h₁⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h (D.codeEq t) (p := 36) (dest := 42) (v := 1) rfl rfl (by decide)
  obtain ⟨b,r₂,h₂⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₁ (D.codeEq t) (D.window t) 2 [] args rfl
    ⟨congrArg some (low32_ofNat hp),congrArg some (low32_ofNat hc),by live⟩
  obtain ⟨c,r₃,h₃⟩ := unsigned (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₂ (D.codeEq t) true 32 40 39 38 (u (idx t/p.degree)) (u p.matrix.cols) rfl rfl rfl
    (by omega) (by omega) (by omega)
  have div := div_word hp hc
  have rem : u (idx t/p.degree) - low32 (u (idx t/p.degree) / u p.matrix.cols)*u p.matrix.cols =
      u (col t) := by rw [div,Raw.rem_word];rfl
  obtain ⟨a',r₄,h₄⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₃ (D.codeEq t) (D.window t) 4 [] (srcRegs t L 0) rfl
    ⟨rfl,congrArg some rem,congrArg some div,by live⟩
  exact ⟨_,r₁.before (r₂.before (r₃.before r₄)),h₄⟩

end SigabaNeo.Lattices.GPU.Project.U32
