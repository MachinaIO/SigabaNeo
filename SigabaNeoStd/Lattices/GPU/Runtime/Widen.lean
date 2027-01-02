import SigabaNeoStd.Lattices.GPU.Runtime.Lanes
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeWidenAdd
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeBitCount

/-! Whole-grid execution of the integer primitives used in multi-word operations. -/
namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Shape where
  rows : ℕ
  cols : ℕ
  degree : ℕ
  limbs : ℕ
  extra : List UInt64

namespace Shape
def params (p : Shape) := [u p.rows,u p.cols,u p.degree,u p.limbs] ++ p.extra
def count (p : Shape) := p.rows*p.cols
def width (p : Shape) := p.degree*p.limbs
def size (p : Shape) := p.count*p.width
end Shape

structure Fits (n : ℕ) : Prop where
  pos : 0 < n
  limit : n ≤ (2^31-1)*256

theorem Fits.small {n : ℕ} (h : Fits n) : n < 2^60 := lt_of_le_of_lt h.limit (by decide)

variable {a : ℕ} {p : Shape} {P : Machine (Pointwise.Id p.size)}
  {t : Pointwise.Id p.size} {L : PtxHeapLayout a 1} {C : List PInstr}
  {ins : Fin a → ByteArray} {N : Mem} {s : Thread} {i : ℕ}

abbrev Flat (p : Shape) (P : Machine (Pointwise.Id p.size)) (L : PtxHeapLayout a 1)
    (C : List PInstr) (ins : Fin a → ByteArray) :=
  Pointwise.LaunchDevice P C L p.params ins Lanes.entryRegs

def atGuard (p : Shape) (L : PtxHeapLayout a 1) (i : ℕ) : SymRegs :=
  [(22,if p.size ≤ i then 1 else 0),(21,u i),(14,u p.size),(3,u (Grid.blocksFor p.size).toNat),
   (17,256),(5,u L.inViewsDescAddr),(6,u L.outViewsDescAddr)]

theorem start (D : Flat p P L C ins) (ok : Fits p.size)
    (pre : C.take 19 = widenAdd_kernel.body.take 19) (t : Pointwise.Id p.size) :
    ∃ z, Lane P t (ro 1) P.init N (P.env t).start z blank ∧
      Abs z 19 (atGuard p L (index t)) := by
  have he := Lanes.laneIndex t
  have len : u p.cols * u p.rows * u p.degree * u p.limbs = u p.size := by
    simp only [← UInt64.ofNat_mul, Shape.size,Shape.count,Shape.width,Nat.mul_comm p.cols p.rows,
      Nat.mul_assoc]
  have cmp : (if (u p.cols * u p.rows * u p.degree * u p.limbs).toNat ≤
      (wide (u t.1) 256 + low32 (u t.2)).toNat then (1 : UInt64) else 0) =
      (if p.size ≤ index t then 1 else 0) := by
    rw [he, len, toNat_ofNat_lt (ok.small.trans (by decide)),
      toNat_ofNat_lt ((Pointwise.index_lt ok.limit t).trans (by decide))]
  have v := D.view t
  refine straight (D.start t) (D.codeEq t) (D.window t) 19
    [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,
     u p.cols,u p.rows,u p.degree,u p.limbs] (atGuard p L (index t))
    (by rw [List.drop_zero,pre]; rfl) ?_
  rw [List.drop_zero,pre]
  exact ⟨v.p0,v.p1,v.p2,v.scalar 1 (by simp [Shape.params]),v.scalar 0 (by simp [Shape.params]),
    v.scalar 2 (by simp [Shape.params]),v.scalar 3 (by simp [Shape.params]),
    congrArg some cmp,congrArg some he,congrArg some len,by live⟩

theorem finished {f : ℕ → UInt64} (D : Flat p P L C ins) (ok : Fits p.size)
    (pre : C.take 19 = widenAdd_kernel.body.take 19) (pc : ℕ)
    (idle : C[19]? = some (some (22,true),.bra pc)) (done : C[pc]? = some (none,.exit))
    (body : ∀ t : Pointwise.Id p.size, index t < p.size →
      ∀ s, Abs s 19 (atGuard p L (index t)) →
      ∃ z, Pointwise.Run P t f s z (Pointwise.write p.size (index t)) ∧ Abs z pc [])
    (t : Pointwise.Id p.size) : Pointwise.Finished P t f := by
  let N := results P.init 0 (Pointwise.result p.size f)
  obtain ⟨_,r,h⟩ := start (N := N) D ok pre t
  by_cases hi : index t < p.size
  · obtain ⟨_,q,g⟩ := body t hi _ h
    exact Pointwise.done (r.before q) g (D.codeEq t) done
  · have stop : (if p.size ≤ index t then (1:UInt64) else 0) = 1 := ite_eq_left (by omega)
    obtain ⟨_,q,g⟩ := taken (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
      (v := 1) idle (congrArg some stop) (by decide)
    refine Pointwise.done ?_ g (D.codeEq t) done
    rw [Pointwise.idle hi]
    exact r.before q

def sum (x y : ℕ → UInt64) (i : ℕ) := low32 (y i) + low32 (x i)

def sumInputs (n : ℕ) (x y : ℕ → UInt64) : Fin 2 → ByteArray := ![ofDwords n x,ofDwords n y]

theorem addBody {x y : ℕ → UInt64} {L : PtxHeapLayout 2 1}
    (D : Flat p P L widenAdd_kernel.body (sumInputs p.size x y)) (ok : Fits p.size)
    (hi : i < p.size) (h : Abs s 19 (atGuard p L i)) :
    ∃ z, Pointwise.Run P t (sum x y) s z (Pointwise.write p.size i) ∧ Abs z 43 [] := by
  have v := D.view t
  have rx := read32 v (f := x) 0 rfl hi
  have ry := read32 v (f := y) 1 rfl hi
  have wr := write64 v (outs := Pointwise.result p.size (sum x y))
    (status := 0) (base := P.init) (f := sum x y) 0 rfl rfl hi
  have test : (if p.size ≤ i then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have shift : shl64 (u i) 2 = u (4*i) := by
    rw [Nat.mul_comm 4]
    exact shl_ofNat (s := 2) (by decide) (by have := ok.small; change i*4 < 2^64; omega)
  have shiftOut : shl64 (u i) 3 = u (8*i) := shl64_ofNat (hi.trans ok.small)
  unfold addPtr at rx ry wr
  rw [← shift] at rx ry
  rw [← shiftOut] at wr
  have stop := Lanes.stop ok.limit hi
  rw [← Lanes.step] at stop
  rw [← Pointwise.active hi]
  exact block h (D.codeEq t) (D.window t) 24
    [u (L.inAddrs 0),low32 (x i),u (L.inAddrs 1),low32 (y i),u (L.outAddrs 0)]
    [bytes 6 (8*i) 8] [] rfl (by rw [Pointwise.active hi]; exact Pointwise.free p.size i)
    ⟨congrArg some test,v.input 0,rx,v.input 1,ry,v.output 0,wr,congrArg some stop,trivial⟩

theorem add_terminates (p : Shape) (x y : ℕ → UInt64) (ok : Fits p.size) :
    Block.semantics.Terminates widenAdd_prog (some (Grid.config (Grid.blocksFor p.size)))
      p.params 2 1 (sumInputs p.size x y) (fun _ => 8) ByteArray.empty (Pointwise.sizes p.size)
      (fun _ => 8) 0 [] 0 (Pointwise.result p.size (sum x y)) :=
  Pointwise.terminatesOfStart (name := "lattice_rt_widen_add") («entry» := Lanes.entryRegs)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ (Lanes.starts rfl p.size) rfl ok.pos ok.limit
    (fun d => finished d ok rfl 43 rfl rfl (fun _ hi _ h => addBody d ok hi h))

def ones (x : UInt64) := ((List.range 64).filter x.toNat.testBit).length

theorem ones_le (x : UInt64) : ones x ≤ 64 :=
  (List.length_filter_le _ _).trans (List.length_range.le)

def pop (x : ℕ → UInt64) (i : ℕ) := u (ones (x i))

private theorem popStep {x : UInt64} {ρ : SymRegs} {T : Type}
    {Q : Machine T} {j : T} {M : Mem}
    (h : Abs s 30 ρ) (hc : (Q.env j).code = bitCount_kernel.body)
    (hx : look ρ 32 = some x) :
    ∃ z, Lane Q j (ro 1) M N s z blank ∧ Abs z 31 ((33,u (ones x))::ρ) := by
  have act : (Q.env j).code[s.pc]? = some (none,.alu (.popc 64) 33 [.reg 32]) := by
    rw [hc,h.2.1]; rfl
  have hv : ([.reg 32] : List (Src Reg)).mapM (s.val (Q.env j)) = some [x.toNat] := by
    simp [TState.val,h.2.2 _ _ hx]
  have step := ptx_step_alu h.1 act rfl hv rfl
  have ev : (AluOp.popc 64).apply [x.toNat] = (u (ones x)).toNat := by
    rw [toNat_ofNat_lt (by have := ones_le x;omega)]; rfl
  rw [ev] at step
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,act]) step,h.set _ _⟩

def popRegs (n : ℕ) (L : PtxHeapLayout 1 1) (i : ℕ) (x : UInt64) : SymRegs :=
  [(32,x),(30,u (8*i)),(27,u (Lanes.stride n)),(21,u i),(14,u n),(24,u L.outViewsDescAddr)]

theorem popBody {x : ℕ → UInt64} {L : PtxHeapLayout 1 1}
    (D : Flat p P L bitCount_kernel.body (fun _ => ofWords p.size x)) (ok : Fits p.size)
    (hi : i < p.size) (h : Abs s 19 (atGuard p L i)) :
    ∃ z, Pointwise.Run P t (pop x) s z (Pointwise.write p.size i) ∧ Abs z 39 [] := by
  let N := results P.init 0 (Pointwise.result p.size (pop x))
  have v := D.view t
  have test : (if p.size ≤ i then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have shift : shl64 (u i) 3 = u (8*i) := shl64_ofNat (hi.trans ok.small)
  have rd := v.read 0 8 (8*i) (.inr rfl) (by omega)
    (by rw [ofWords_size];omega) (x i).toNat (x i).toNat_lt (fun j hj => ofWords_byte _ hi hj)
  unfold addPtr at rd
  rw [← shift] at rd
  obtain ⟨_,r₁,h₁⟩ := straight (M := P.init) (N := N) (R := ro 1) h (D.codeEq t)
    (D.window t) 11 [u (L.inAddrs 0), x i] (popRegs p.size L i (x i)) rfl
    ⟨congrArg some test,v.input 0,rd,rfl,congrArg some shift,congrArg some (Lanes.step _),by live⟩
  obtain ⟨_,r₂,h₂⟩ := popStep (x := x i) (M := P.init) (N := N) h₁ (D.codeEq t) rfl
  have wr := write64 v (outs := Pointwise.result p.size (pop x))
    (status := 0) (base := P.init) (f := pop x) 0 rfl rfl hi
  have keep : low32 (u (ones (x i))) = pop x i :=
    low32_ofNat (by have := ones_le (x i); omega)
  rw [← keep] at wr
  rw [← Pointwise.active hi]
  obtain ⟨z,r₃,h₃⟩ := block (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t)
    (D.window t) 8 [u (L.outAddrs 0)] [bytes 6 (8*i) 8] [] rfl
    (by rw [Pointwise.active hi]; exact Pointwise.free p.size i)
    ⟨v.output 0,wr,congrArg some (Lanes.stop ok.limit hi),trivial⟩
  exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem pop_terminates (p : Shape) (x : ℕ → UInt64) (ok : Fits p.size) :
    Block.semantics.Terminates bitCount_prog (some (Grid.config (Grid.blocksFor p.size)))
      p.params 1 1 (fun _ => ofWords p.size x) (fun _ => 8) ByteArray.empty
      (Pointwise.sizes p.size) (fun _ => 8) 0 [] 0 (Pointwise.result p.size (pop x)) :=
  Pointwise.terminatesOfStart (name := "lattice_rt_bit_count") («entry» := Lanes.entryRegs)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ (Lanes.starts rfl p.size) rfl ok.pos ok.limit
    (fun d => finished d ok rfl 39 rfl rfl (fun _ hi _ h => popBody d ok hi h))

end SigabaNeo.Lattices.GPU.Runtime.Wide
