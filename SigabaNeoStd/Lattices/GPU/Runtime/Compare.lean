import SigabaNeoStd.Lattices.GPU.Runtime.Groups

/-! Comparison of arbitrary-length integers in most-significant-word order.
The generated loop exits at the first unequal digit. -/
namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false


def less (n : ℕ) (x y : ℕ → UInt64) (i : ℕ) : ℕ → ℕ → UInt64
  | 0, _ => 0
  | k+1, j =>
    let r := j*n+i
    if x r = y r then less n x y i k (j+1)
    else if (x r).toNat < (y r).toNat then 1 else 0

def compareWords (p : Shape) (x y : ℕ → UInt64) (i : ℕ) := less p.count x y i p.width 0
def compareInputs (p : Shape) (x y : ℕ → UInt64) : Fin 2 → ByteArray :=
  ![ofWords p.size x,ofWords p.size y]

namespace Compare

abbrev Code (p : Shape) (P : Machine (Pointwise.Id p.count)) (L : Layout) (x y : ℕ → UInt64) :=
  GridOf p P L wideLt_kernel.body (compareInputs p x y)

variable {p : Shape} {P : Machine (Pointwise.Id p.count)}
  {t : Pointwise.Id p.count} {L : PtxHeapLayout 2 1}
  {x y : ℕ → UInt64} {M N : Mem} {s : Thread} {i : ℕ}

def loopRegs (p : Shape) (L : Layout) (i j : ℕ) :=
  (29,u j)::(30,u (L.inAddrs 0))::(32,u (L.inAddrs 1))::(13,u p.width)::regs p L i

def testRegs (p : Shape) (L : Layout) (i j : ℕ) (a b : UInt64) :=
  (40,if a = b then (1:UInt64) else 0)::(39,a)::(38,b)::loopRegs p L i (j+1)

def outRegs (p : Shape) (L : Layout) (i : ℕ) (v : UInt64) :=
  (42,v)::regs p L i

theorem read (D : Code p P L x y) (mem : p.size < 2^60)
    (hi : i < p.count) {j : ℕ} (hj : j < p.width) (h : Abs s 31 (loopRegs p L i j)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧
      Abs z 40 (testRegs p L i j (x (j*p.count+i)) (y (j*p.count+i))) := by
  have v := D.view t
  have lt : j*p.count+i < p.size := calc
    _ < (j+1)*p.count := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ p.width*p.count := Nat.mul_le_mul_right _ hj
    _ = p.size := Nat.mul_comm _ _
  have rx := v.read 0 8 (8*(j*p.count+i)) (.inr rfl) (by omega)
    (by change _ ≤ (ofWords p.size x).size;rw [ofWords_size];omega) _ (UInt64.toNat_lt _)
    (fun k hk => ofWords_byte x lt hk)
  have ry := v.read 1 8 (8*(j*p.count+i)) (.inr rfl) (by omega)
    (by change _ ≤ (ofWords p.size y).size;rw [ofWords_size];omega) _ (UInt64.toNat_lt _)
    (fun k hk => ofWords_byte y lt hk)
  have shift : shl64 (u j * u p.count + u i) 3 = u (8*(j*p.count+i)) := by
    rw [← UInt64.ofNat_mul,← UInt64.ofNat_add]
    exact shl64_ofNat (lt.trans mem)
  unfold addPtr at rx ry
  rw [← shift] at rx ry
  exact straight h (D.codeEq t) (D.window t) 9 [y (j*p.count+i),x (j*p.count+i)]
    (testRegs p L i j (x (j*p.count+i)) (y (j*p.count+i))) rfl
    ⟨ry,rx,rfl,rfl,rfl,congrArg some (UInt64.ofNat_add j 1).symm,by live⟩

theorem different (D : Code p P L x y) {j : ℕ} {a b : UInt64}
    (ne : a ≠ b) (h : Abs s 40 (testRegs p L i j a b)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧
      Abs z 48 (outRegs p L i (if a.toNat < b.toNat then 1 else 0)) := by
  obtain ⟨_,r₁,h₁⟩ := fall (R := ro 1) (M := M) (N := N) h (D.codeEq t)
    (dest := 42) (p := 40) rfl (congrArg some (ite_eq_right ne))
  obtain ⟨_,r₂,h₂⟩ := branch (R := ro 1) (M := M) (N := N) h₁ (D.codeEq t)
    (g := none) (dest := 46) rfl rfl
  have sel : (if (if a.toNat < b.toNat then (1:UInt64) else 0) = 0 then u 0 else u 1) =
      (if a.toNat < b.toNat then 1 else 0) := by split_ifs <;> first | rfl | contradiction
  obtain ⟨z,r₃,h₃⟩ := straight (R := ro 1) (M := M) (N := N) h₂ (D.codeEq t)
    (D.window t) 2 [] (outRegs p L i (if a.toNat < b.toNat then 1 else 0)) rfl
    ⟨congrArg some sel,by live⟩
  exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem equal (D : Code p P L x y) (ok : Groups p) {j : ℕ} {a : UInt64}
    (hj : j < p.width) (h : Abs s 40 (testRegs p L i j a a)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧
      Abs z 44 ((41,if j+1 < p.width then 1 else 0)::(42,0)::loopRegs p L i (j+1)) := by
  obtain ⟨_,r₁,h₁⟩ := taken (R := ro 1) (M := M) (N := N) h (D.codeEq t)
    (dest := 42) (p := 40) (v := 1) rfl (congrArg some (ite_eq_left (Eq.refl a))) (by decide)
  have hi := ok.width_lt
  have test : (if (u (j+1)).toNat < (u p.width).toNat then (1:UInt64) else 0) =
      (if j+1 < p.width then 1 else 0) := by
    rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  obtain ⟨z,r₂,h₂⟩ := straight (R := ro 1) (M := M) (N := N) h₁ (D.codeEq t)
    (D.window t) 2 []
    ((41,if j+1 < p.width then 1 else 0)::(42,0)::loopRegs p L i (j+1))
    rfl ⟨congrArg some test,by live⟩
  exact ⟨z,r₁.before r₂,h₂⟩

theorem scan (D : Code p P L x y) (ok : Groups p) (mem : p.size < 2^60)
    (hi : i < p.count) (k j : ℕ) (endAt : j+(k+1) = p.width)
    (h : Abs s 31 (loopRegs p L i j)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧
      Abs z 48 (outRegs p L i (less p.count x y i (k+1) j)) := by
  induction k generalizing j s with
  | _ =>
    have hj : j < p.width := by omega
    obtain ⟨_,r₁,h₁⟩ := read (t := t) (N := N) D mem hi hj h
    rw [less]
    by_cases eq : x (j*p.count+i) = y (j*p.count+i)
    · rw [ite_eq_left eq]
      rw [eq] at h₁
      obtain ⟨_,r₂,h₂⟩ := equal (t := t) (M := P.init) (N := N) D ok hj h₁
      first
      | have last : ¬j+1 < p.width := by omega
        obtain ⟨_,r₃,h₃⟩ := fall (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t)
          (dest := 31) (p := 41) rfl (congrArg some (ite_eq_right last))
        obtain ⟨z,r₄,h₄⟩ := branch (R := ro 1) (M := P.init) (N := N) h₃ (D.codeEq t)
          (dest := 48) (g := none) rfl rfl
        exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),h₄.sub (Live.sub (by rw [less];live))⟩
      | rename_i k ih _ _
        have more : j+1 < p.width := by omega
        obtain ⟨_,r₃,h₃⟩ := taken (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t)
          (dest := 31) (p := 41) (v := 1) rfl (congrArg some (ite_eq_left more)) (by decide)
        obtain ⟨z,r₄,h₄⟩ := ih (j+1) (by omega) (h₃.sub (Live.sub (by live)))
        exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),h₄⟩
    · rw [ite_eq_right eq]
      obtain ⟨z,r₂,h₂⟩ := different (t := t) (M := P.init) (N := N) D eq h₁
      exact ⟨z,r₁.before r₂,h₂⟩

theorem body (D : Code p P L x y) (ok : Groups p) (mem : p.size < 2^60)
    (hi : i < p.count) (h : Abs s 25 (active p L i)) :
    ∃ z, Pointwise.Run P t (compareWords p x y) s z (Pointwise.write p.count i) ∧
      Abs z 56 [] := by
  let N := results P.init 0 (Pointwise.result p.count (compareWords p x y))
  have v := D.view t
  obtain ⟨_,r₁,h₁⟩ := straight (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
    (D.window t) 6 [u (L.inAddrs 0),u (L.inAddrs 1)] (loopRegs p L i 0)
    rfl ⟨v.input 0,v.input 1,by live⟩
  have pos := ok.width_pos
  obtain ⟨_,r₂,h₂⟩ := scan (t := t) (N := N) D ok mem hi (p.width-1) 0 (by omega) h₁
  rw [Nat.sub_add_cancel pos] at h₂
  have wr := write64 v (outs := Pointwise.result p.count (compareWords p x y))
    (status := 0) (base := P.init) (f := compareWords p x y) 0 rfl rfl hi
  have shift : shl64 (u i) 3 = u (8*i) := shl64_ofNat (hi.trans ok.small)
  unfold addPtr at wr
  rw [← shift] at wr
  rw [← Pointwise.active hi]
  obtain ⟨z,r₃,h₃⟩ := block (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t)
    (D.window t) 8 [u (L.outAddrs 0)] [bytes 6 (8*i) 8] [] rfl
    (by rw [Pointwise.active hi]; exact Pointwise.free p.count i)
    ⟨v.output 0,wr,congrArg some (Lanes.stop ok.limit hi),trivial⟩
  exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem terminates (p : Shape) (x y : ℕ → UInt64) (ok : Groups p) (mem : p.size < 2^60) :
    Block.semantics.Terminates wideLt_prog (some (Grid.config (Grid.blocksFor p.count)))
      p.params 2 1 (compareInputs p x y) (fun _ => 8) ByteArray.empty (Pointwise.sizes p.count)
      (fun _ => 8) 0 [] 0 (Pointwise.result p.count (compareWords p x y)) :=
  Pointwise.terminatesOfStart (name := "lattice_rt_wide_lt") («entry» := Lanes.entryRegs)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ (Lanes.starts rfl p.count) rfl ok.pos ok.limit
    (fun d => grouped (pc := 66) d ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ hi _ h => body d ok mem hi h))

end Compare
end SigabaNeo.Lattices.GPU.Runtime.Wide
