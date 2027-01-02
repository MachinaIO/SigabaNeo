import SigabaNeoStd.Lattices.GPU.Runtime.Widen
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeWideLt
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeWindowDot

/-! The common launch and termination argument for the contraction and
comparison kernels. A group of input digits produces one output word. -/
namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Groups (p : Shape) extends Fits p.count where
  width_pos : 0 < p.width
  width_lt : p.width < 2^60

abbrev Layout := PtxHeapLayout 2 1
abbrev GridOf (p : Shape) (P : Machine (Pointwise.Id p.count))
    (L : Layout) (C : List PInstr) (ins : Fin 2 → ByteArray) :=
  Pointwise.LaunchDevice P C L p.params ins Lanes.entryRegs

variable {p : Shape} {P : Machine (Pointwise.Id p.count)}
  {t : Pointwise.Id p.count} {L : PtxHeapLayout 2 1} {C : List PInstr}
  {ins : Fin 2 → ByteArray} {M N : Mem} {s : Thread} {i : ℕ}

def regs (p : Shape) (L : Layout) (i : ℕ) : SymRegs :=
  [(20,u i),(10,u p.count),(25,u (Lanes.stride p.count)),(22,u L.outViewsDescAddr)]

def active (p : Shape) (L : Layout) (i : ℕ) : SymRegs :=
  (5,u L.inViewsDescAddr)::(9,u p.rows)::(13,u p.width)::regs p L i

def before (p : Shape) (L : Layout) (i : ℕ) : SymRegs :=
  [(21,if p.count ≤ i then 1 else 0), (20,u i), (10,u p.count), (13,u p.width),
   (9,u p.rows), (3,u (Grid.blocksFor p.count).toNat),
   (16,256), (5,u L.inViewsDescAddr), (6,u L.outViewsDescAddr)]

structure Ends (C : List PInstr) (pc : ℕ) : Prop where
  init : C.take 18 = wideLt_kernel.body.take 18
  past : C[18]? = some (some (21,true),.bra pc)
  step : (C.drop 19).take 5 = (wideLt_kernel.body.drop 19).take 5
  zero : C[24]? = some (some (26,true),.bra (pc-9))
  halt : C[pc]? = some (none,.exit)
  tail : C[pc-10]? = some (none,.bra pc)

variable {pc : ℕ}

private theorem guard (D : GridOf p P L C ins) (ok : Groups p)
    (path : Ends C pc) (t : Pointwise.Id p.count) :
    ∃ z, Lane P t (ro 1) P.init N (P.env t).start z blank ∧
      Abs z 18 (before p L (index t)) := by
  have he := Lanes.laneIndex t
  have len : u p.cols * u p.rows = u p.count := by
    simp only [← UInt64.ofNat_mul, Shape.count,Nat.mul_comm p.cols p.rows]
  have wid : u p.limbs * u p.degree = u p.width := by
    simp only [← UInt64.ofNat_mul, Shape.width,Nat.mul_comm p.limbs p.degree]
  have cmp : (if (u p.cols * u p.rows).toNat ≤ (wide (u t.1) 256 + low32 (u t.2)).toNat
      then (1:UInt64) else 0) = (if p.count ≤ index t then 1 else 0) := by
    rw [he,len,toNat_ofNat_lt (ok.small.trans (by decide)),
      toNat_ofNat_lt ((Pointwise.index_lt ok.limit t).trans (by decide))]
  have v := D.view t
  refine straight (D.start t) (D.codeEq t) (D.window t) 18
    [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,u p.cols,u p.rows,u p.limbs,u p.degree]
    (before p L (index t)) (by rw [List.drop_zero,path.init];rfl) ?_
  rw [List.drop_zero,path.init]
  exact ⟨v.p0,v.p1,v.p2,v.scalar 1 (by simp [Shape.params]),v.scalar 0 (by simp [Shape.params]),
    v.scalar 3 (by simp [Shape.params]),v.scalar 2 (by simp [Shape.params]),
    congrArg some cmp,congrArg some he,congrArg some len,congrArg some wid,by live⟩

private theorem enter (D : GridOf p P L C ins) (ok : Groups p)
    (path : Ends C pc) (hi : i < p.count) (h : Abs s 18 (before p L i)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧ Abs z 25 (active p L i) := by
  have act : (if p.count ≤ i then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have w : u p.width ≠ 0 := by
    have := ok.width_pos
    rw [Ne, ← UInt64.toNat_inj, toNat_ofNat_lt (ok.width_lt.trans (by decide))]
    exact this.ne'
  have test : (if u p.width = u 0 then (1:UInt64) else 0) = 0 := ite_eq_right w
  obtain ⟨_,r₁,h₁⟩ := fall (R := ro 1) (M := P.init) (N := N)
    h (D.codeEq t) path.past (congrArg some act)
  have interval : check (P.env t) (ro 1) P.init N ((C.drop 19).take 5) (before p L i) [] []
      (fun ρ => Live ρ ((26,0)::active p L i)) := by
    rw [path.step]
    exact ⟨congrArg some test,rfl,rfl,rfl,rfl,rfl,congrArg some (Lanes.step _),by live⟩
  obtain ⟨_,r₂,h₂⟩ := straight h₁ (D.codeEq t) (D.window t) 5 []
    ((26,0)::active p L i) (by change ((C.drop 19).take 5).length = 5;rw [path.step];rfl) interval
  obtain ⟨z,r₃,h₃⟩ := fall (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t) path.zero rfl
  exact ⟨z,r₁.before (r₂.before r₃),h₃.sub (Live.sub (by live))⟩

theorem grouped {f : ℕ → UInt64} (D : GridOf p P L C ins) (ok : Groups p)
    (path : Ends C pc) (body : ∀ t : Pointwise.Id p.count, index t < p.count →
      ∀ s, Abs s 25 (active p L (index t)) →
      ∃ z, Pointwise.Run P t f s z (Pointwise.write p.count (index t)) ∧ Abs z (pc-10) [])
    (t : Pointwise.Id p.count) : Pointwise.Finished P t f := by
  let N := results P.init 0 (Pointwise.result p.count f)
  obtain ⟨_,r,h⟩ := guard (N := N) D ok path t
  by_cases hi : index t < p.count
  · obtain ⟨_,r₁,h₁⟩ := enter (N := N) (t := t) D ok path hi h
    obtain ⟨_,r₂,h₂⟩ := body t hi _ h₁
    obtain ⟨_,r₃,h₃⟩ := branch (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t) path.tail rfl
    exact Pointwise.done (r.before (r₁.before (r₂.after r₃ (Pointwise.free _ _)))) h₃
      (D.codeEq t) path.halt
  · have stop : (if p.count ≤ index t then (1:UInt64) else 0) = 1 := ite_eq_left (by omega)
    obtain ⟨_,q,g⟩ := taken (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
      (v := 1) path.past (congrArg some stop) (by decide)
    refine Pointwise.done ?_ g (D.codeEq t) path.halt
    rw [Pointwise.idle hi]
    exact r.before q

end SigabaNeo.Lattices.GPU.Runtime.Wide
