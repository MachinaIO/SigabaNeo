import SigabaNeoStd.Lattices.GPU.Runtime.Groups

/-! Execution of the sliding dot product on two arrays of 16-bit digits.
Adjacent lanes share the left operand. The right start advances by one
digit per window and skips the padding at the end of a group. -/
namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false


def halfWords (n : ℕ) (f : ℕ → UInt64) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (2*n) =>
    UInt8.ofNat (bits (low16 (f (i.val / 2))).toNat (8*(i.val % 2)) 8)⟩

@[simp] theorem halfWords_size (n : ℕ) (f : ℕ → UInt64) :
    (halfWords n f).size = 2*n := by simp [halfWords,ByteArray.size]

theorem halfWords_byte {n i : ℕ} (f : ℕ → UInt64) (hi : i < n) (j : ℕ) (hj : j < 2) :
    ((halfWords n f).data.getD (2*i+j) 0).toNat =
      bits (low16 (f i)).toNat (8*j) 8 := by
  have hb : 2*i+j < (halfWords n f).data.size := by
    change 2*i+j < (halfWords n f).size; simp only [halfWords_size]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
  simp only [halfWords,Array.getElem_ofFn, show (2*i+j)/2 = i by omega,
    show (2*i+j)%2 = j by omega,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem low16_toNat (x : UInt64) : (low16 x).toNat = x.toNat % 2^16 := by
  rw [low16,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : x.toNat % 2^16 < 2^64)]

namespace Window

def left (p : Shape) (i : ℕ) := i/p.rows*p.width
def right (p : Shape) (i : ℕ) := i/p.rows*(p.width-1)+i
def inputs (p : Shape) (x y : ℕ → UInt64) : Fin 2 → ByteArray :=
  ![halfWords (p.cols*p.width) x,halfWords (p.cols*(p.width-1)+p.count) y]

def total (p : Shape) (x y : ℕ → UInt64) (i k : ℕ) :=
  ∑ j ∈ Finset.range k,
    (low16 (x (left p i + j))).toNat * (low16 (y (right p i + j))).toNat

def output (p : Shape) (x y : ℕ → UInt64) (i : ℕ) := u (total p x y i p.width)

abbrev Code (p : Shape) (P : Machine (Pointwise.Id p.count)) (L : Layout) (x y : ℕ → UInt64) :=
  GridOf p P L windowDot_kernel.body (inputs p x y)

variable {p : Shape} {P : Machine (Pointwise.Id p.count)}
  {t : Pointwise.Id p.count} {L : PtxHeapLayout 2 1}
  {x y : ℕ → UInt64} {M N : Mem} {s : Thread} {i : ℕ}

def keep (p : Shape) (L : Layout) (i : ℕ) :=
  (30,u (L.inAddrs 0))::(31,u (L.inAddrs 1))::(13,u p.width)::regs p L i

def divide (p : Shape) (L : Layout) (i : ℕ) :=
  (35,if ((u i ||| u p.rows) &&& 18446744069414584320) = 0 then (1 : UInt64) else 0)::
    (32,low32 (u p.rows))::(9,u p.rows)::keep p L i

def ready (p : Shape) (L : Layout) (i : ℕ) := (36,u (i/p.rows))::keep p L i

theorem rows (ok : Groups p) : 0 < p.rows ∧ p.rows < 2^64 := by
  have h : 0 < p.rows*p.cols := ok.pos
  have hr : 0 < p.rows := by by_contra! e; simp [show p.rows = 0 by omega] at h
  have hc : 0 < p.cols := by by_contra! e; simp [show p.cols = 0 by omega] at h
  exact ⟨hr, lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hc) (ok.small.trans (by decide))⟩

theorem quotient (D : Code p P L x y) (ok : Groups p) (hi : i < p.count)
    (h : Abs s 34 (divide p L i)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z 40 (ready p L i) := by
  have di : i < 2^64 := hi.trans (ok.small.trans (by decide))
  obtain ⟨hr,lr⟩ := rows ok
  have pos : 0 < (u p.rows).toNat := by rw [toNat_ofNat_lt lr]; exact hr
  have eq : u i / u p.rows = u (i/p.rows) := (UInt64.ofNat_div di lr).symm
  by_cases small : ((u i ||| u p.rows) &&& 18446744069414584320) = 0
  · obtain ⟨h₁,h₂⟩ := (Grid.Index.high_mask _ _).mp small
    obtain ⟨_,r₁,s₁⟩ := taken (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (dest := 37) (p := 35) (v := 1) rfl (congrArg some (ite_eq_left small)) (by decide)
    obtain ⟨_,r₂,s₂⟩ := straight (R := ro 1) (M := M) (N := N) s₁ (D.codeEq t)
      (D.window t) 1 [] ((37,u i)::(32,u p.rows)::keep p L i) rfl
      ⟨congrArg some ((low_iff _).mpr h₁),congrArg some ((low_iff _).mpr h₂),by live⟩
    obtain ⟨_,r₃,s₃⟩ := unsigned (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      true 32 38 37 32 (u i) (u p.rows) rfl rfl rfl h₁ h₂ pos
    obtain ⟨z,r₄,s₄⟩ := straight (R := ro 1) (M := M) (N := N) s₃ (D.codeEq t)
      (D.window t) 1 [] (ready p L i) rfl
      ⟨congrArg some ((low_div _ _ h₁).trans eq),by live⟩
    exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),s₄⟩
  · obtain ⟨_,r₁,s₁⟩ := fall (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (dest := 37) (p := 35) rfl (congrArg some (ite_eq_right small))
    obtain ⟨_,r₂,s₂⟩ := unsigned (R := ro 1) (M := M) (N := N) s₁ (D.codeEq t)
      true 64 36 20 9 (u i) (u p.rows) rfl rfl rfl (UInt64.toNat_lt _) (UInt64.toNat_lt _) pos
    obtain ⟨z,r₃,s₃⟩ := branch (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      (g := none) (dest := 40) rfl rfl
    refine ⟨z,r₁.before (r₂.before r₃),s₃.sub (Live.sub ?_)⟩
    exact ⟨congrArg some eq,by live⟩

def loopRegs (p : Shape) (L : Layout) (x y : ℕ → UInt64) (i j : ℕ) :=
  (42,u j)::(43,u (total p x y i j))::(39,u (left p i))::(41,u (right p i))::keep p L i

theorem init (D : Code p P L x y) (ok : Groups p) (hi : i < p.count)
    (h : Abs s 25 (active p L i)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧ Abs z 45 (loopRegs p L x y i 0) := by
  have v := D.view t
  obtain ⟨_,r₁,s₁⟩ := straight (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
    (D.window t) 9 [u (L.inAddrs 0),u (L.inAddrs 1)] (divide p L i)
    rfl ⟨v.input 0,v.input 1,by live⟩
  obtain ⟨_,r₂,s₂⟩ := quotient (t := t) (M := P.init) (N := N) D ok hi s₁
  have l : u (i/p.rows)*u p.width = u (left p i) := (UInt64.ofNat_mul _ _).symm
  have r : u (i/p.rows)*u p.width-u (i/p.rows)+u i = u (right p i) := by
    have hmul := Nat.le_mul_of_pos_right (i/p.rows) ok.width_pos
    rw [← UInt64.ofNat_mul,← UInt64.ofNat_sub hmul,← UInt64.ofNat_add,right,
      Nat.mul_sub,Nat.mul_one]
  have tz : (0 : UInt64) = u (total p x y i 0) := by simp [total,u]
  obtain ⟨z,r₃,h₃⟩ := straight (R := ro 1) (M := P.init) (N := N) s₂ (D.codeEq t)
    (D.window t) 5 [] (loopRegs p L x y i 0)
    rfl ⟨rfl,congrArg some tz,congrArg some l,congrArg some r,by live⟩
  exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem bounds (ok : Groups p) (hi : i < p.count) {j : ℕ} (hj : j < p.width) :
    left p i + j < p.cols*p.width ∧ right p i + j < p.cols*(p.width-1)+p.count := by
  have group : i/p.rows < p.cols := by
    rw [Nat.div_lt_iff_lt_mul (rows ok).1,Nat.mul_comm]; exact hi
  have a := Nat.mul_le_mul_right p.width group
  have b := Nat.mul_le_mul_right (p.width-1) group
  rw [Nat.succ_mul] at a b
  unfold left right
  omega

theorem shift (j k : ℕ) : shl64 (u j + u k) 1 = u (2*(j+k)) := by
  rw [← UInt64.ofNat_add,show (1:UInt64) = u 1 by rfl,shl64_one,
    ← UInt64.ofNat_add,two_mul]

theorem advance (p : Shape) (x y : ℕ → UInt64) (i j : ℕ) :
    wide (low16 (y (right p i+j))) (low16 (x (left p i+j))) + u (total p x y i j) =
      u (total p x y i (j+1)) := by
  have e : ∀ a : UInt64, (low16 a).toNat % 2^32 = (low16 a).toNat := by
    intro a; rw [low16_toNat,Nat.mod_eq_of_lt (by omega : a.toNat % 2^16 < 2^32)]
  rw [wide,e,e,← UInt64.ofNat_add,total,total,Finset.sum_range_succ,Nat.add_comm,Nat.mul_comm]

theorem step (D : Code p P L x y) (ok : Groups p) (hi : i < p.count)
    {j : ℕ} (hj : j < p.width) (h : Abs s 45 (loopRegs p L x y i j)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧
      Abs z 57 ((53,if j+1 < p.width then 1 else 0)::loopRegs p L x y i (j+1)) := by
  have v := D.view t
  obtain ⟨a,b⟩ := bounds ok hi hj
  have rx := v.readAligned 0 2 (2*(left p i+j)) (.inr (.inl rfl)) (by omega)
    (by change _ ≤ (halfWords (p.cols*p.width) x).size; rw [halfWords_size]; omega)
    (low16 (x (left p i+j))).toNat (by rw [low16_toNat]; exact Nat.mod_lt _ (by decide))
    (fun k hk => halfWords_byte x a k hk)
  have ry := v.readAligned 1 2 (2*(right p i+j)) (.inr (.inl rfl)) (by omega)
    (by change _ ≤ (halfWords (p.cols*(p.width-1)+p.count) y).size; rw [halfWords_size]; omega)
    (low16 (y (right p i+j))).toNat (by rw [low16_toNat]; exact Nat.mod_lt _ (by decide))
    (fun k hk => halfWords_byte y b k hk)
  have test : (if (u j + u 1).toNat < (u p.width).toNat then (1:UInt64) else 0) =
      (if j+1 < p.width then 1 else 0) := by
    have := ok.width_lt
    rw [← UInt64.ofNat_add,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  unfold addPtr at rx ry
  rw [← shift,UInt64.add_comm (u (left p i)) (u j)] at rx
  rw [← shift] at ry
  refine straight h (D.codeEq t) (D.window t) 12
    [low16 (x (left p i+j)),low16 (y (right p i+j))]
    ((53,if j+1 < p.width then 1 else 0)::loopRegs p L x y i (j+1)) rfl ?_
  exact ⟨rx,ry,congrArg some test,congrArg some (UInt64.ofNat_add j 1).symm,
    congrArg some (advance p x y i j),by live⟩

theorem scan (D : Code p P L x y) (ok : Groups p) (hi : i < p.count)
    (k j : ℕ) (endAt : j+(k+1) = p.width) (h : Abs s 45 (loopRegs p L x y i j)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧
      Abs z 58 ((43,output p x y i)::regs p L i) := by
  induction k generalizing j s with
  | zero =>
    obtain ⟨_,r₁,h₁⟩ := step (t := t) (N := N) D ok hi (by omega) h
    have last : ¬j+1 < p.width := by omega
    obtain ⟨z,r₂,h₂⟩ := fall (R := ro 1) (M := P.init) (N := N) h₁ (D.codeEq t)
      (dest := 45) (p := 53) rfl (congrArg some (ite_eq_right last))
    rw [show j+1 = p.width by omega] at h₂
    exact ⟨z,r₁.before r₂,h₂.sub (Live.sub (by live))⟩
  | succ k ih =>
    obtain ⟨_,r₁,h₁⟩ := step (t := t) (N := N) D ok hi (by omega) h
    have more : j+1 < p.width := by omega
    obtain ⟨_,r₂,h₂⟩ := taken (R := ro 1) (M := P.init) (N := N) h₁ (D.codeEq t)
      (dest := 45) (p := 53) (v := 1) rfl (congrArg some (ite_eq_left more)) (by decide)
    obtain ⟨z,r₃,h₃⟩ := ih (j+1) (by omega) (h₂.sub (Live.sub (by live)))
    exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem body (D : Code p P L x y) (ok : Groups p)
    (hi : i < p.count) (h : Abs s 25 (active p L i)) :
    ∃ z, Pointwise.Run P t (output p x y) s z (Pointwise.write p.count i) ∧
      Abs z 66 [] := by
  let N := results P.init 0 (Pointwise.result p.count (output p x y))
  have v := D.view t
  obtain ⟨_,r₁,h₁⟩ := init (t := t) (N := N) D ok hi h
  have pos := ok.width_pos
  obtain ⟨_,r₂,h₂⟩ := scan (t := t) (N := N) D ok hi (p.width-1) 0 (by omega) h₁
  have wr := write64 v (outs := Pointwise.result p.count (output p x y))
    (status := 0) (base := P.init) (f := output p x y) 0 rfl rfl hi
  have sh : shl64 (u i) 3 = u (8*i) := shl64_ofNat (hi.trans ok.small)
  unfold addPtr at wr
  rw [← sh] at wr
  rw [← Pointwise.active hi]
  obtain ⟨z,r₃,h₃⟩ := block (R := ro 1) (M := P.init) (N := N) h₂ (D.codeEq t)
    (D.window t) 8 [u (L.outAddrs 0)] [bytes 6 (8*i) 8] [] rfl
    (by rw [Pointwise.active hi]; exact Pointwise.free p.count i)
    ⟨v.output 0,wr,congrArg some (Lanes.stop ok.limit hi),trivial⟩
  exact ⟨z,r₁.before (r₂.before r₃),h₃⟩

theorem terminates (p : Shape) (x y : ℕ → UInt64) (ok : Groups p) :
    Block.semantics.Terminates windowDot_prog (some (Grid.config (Grid.blocksFor p.count)))
      p.params 2 1 (inputs p x y) (fun _ => 8) ByteArray.empty (Pointwise.sizes p.count)
      (fun _ => 8) 0 [] 0 (Pointwise.result p.count (output p x y)) :=
  Pointwise.terminatesOfStart (name := "lattice_rt_window_dot") («entry» := Lanes.entryRegs)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ (Lanes.starts rfl p.count) rfl ok.pos ok.limit
    (fun d => grouped (pc := 76) d ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ hi _ h => body d ok hi h))

end Window
end SigabaNeo.Lattices.GPU.Runtime.Wide
