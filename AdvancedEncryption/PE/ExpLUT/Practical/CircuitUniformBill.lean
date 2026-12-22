import PE.ExpLUT.Practical.CircuitUniformMeter
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Portable Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

structure Scale (n w : ℕ) : Prop where
  pos : 1 ≤ n
  wide : n ≤ w

def Bill (w c : ℕ) (x : List Bool) := x.length ≤ c*(150*w)

theorem Bill.le (h : Bill w m x) (l : m ≤ n) : Bill w n x :=
  Nat.le_trans h (Nat.mul_le_mul_right _ l)

theorem Bill.add (h : Bill w m x) (l : Bill w n y) : Bill w (m+n) (x++y) := by
  unfold Bill at *
  rw [List.length_append,Nat.add_mul]
  omega

theorem Bill.drop (h : Bill w m x) (d : ℕ) : Bill w m (x.drop d) := by
  unfold Bill at *
  rw [List.length_drop]; omega

theorem flat {l : List A} {p : A → List Bool} (a : ∀ i ∈ l, Bill w n (p i)) :
    Bill w (l.length*n) (l.flatMap p) := by
  induction l with
  | nil => simp [Bill]
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (a x (by simp)).add (ih (fun i e => a i (List.mem_cons_of_mem _ e)))

variable (s : Scale n w)
include s
theorem gate {x : Bin} (h : x.top ≤ 30*w) : Bill w 1 x.bits := by
  obtain ⟨_,_⟩ := s
  unfold Bin.top at h
  rw [Bill,Bin.bits]
  simp only [List.length_append,Assembler.unary_length,one_mul,
    show Op.load.tag.length = 4 from rfl, show Op.combine.tag.length = 5 from rfl,
    show Op.save.tag.length = 6 from rfl,show (lit none).length = 2 from rfl,
    show (truth x.fn).length = 4 from rfl]
  omega

theorem gateList {l : List Bin} (h : ∀ x ∈ l, x.top ≤ 30*w) :
    Bill w l.length (l.flatMap Bin.bits) :=
  (flat (fun x a => gate s (h x a))).le (by simp)

theorem signal {x : Ref} (k : Assembler.Op) (h : x.addr ≤ 30*w) : Bill w 1 (Ref.bits k x) := by
  have t : k.tag.length ≤ 8 := by cases k <;> decide
  have e : (lit x.lit).length = 2 := by cases x.lit <;> rfl
  obtain ⟨_,_⟩ := s
  simp only [Bill,Ref.bits,List.length_append,Assembler.unary_length,e,one_mul]
  omega

theorem reader (m a : ℕ) (h : m+a ≤ 30*w) : Bill w (a+2) (inputBits m a) := by
  have l := s.pos.trans s.wide
  have e : Bill w 1 Op.start.tag := by
    rw [Bill,show Op.start.tag.length = 1 from rfl]; omega
  have u : Bill w (a*1) ((List.range a).flatMap (fun i => Op.copy.tag ++ unary (m+i))) := by
    apply Bill.le (flat (n := 1) ?_) (by simp)
    intro i hi
    have := List.mem_range.mp hi
    simp only [Bill,List.length_append,Assembler.unary_length,show Op.copy.tag.length = 2 from rfl]
    omega
  have v : Bill w 1 (Op.check.tag ++ unary (m+a)) := by
    simp only [Bill,List.length_append,Assembler.unary_length,show Op.check.tag.length = 3 from rfl]
    omega
  exact ((e.add u).add v).le (by omega)

theorem cap {k : Kernel} (e : FitsKernel k n) (a : ℕ) (z : a ≤ 25*w) :
    Bill w (2*n+1) (k.move a).body := by
  have h := s.wide
  obtain ⟨u,v,g,l,t⟩ := e
  have q : Bill w n ((k.move a).ops.flatMap Bin.bits) := by
    apply Bill.le (gateList s ?_) (by simp [Kernel.move]; assumption)
    intro i hi
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp hi
    have := g j b
    simp only [Bin.top,Bin.move] at this ⊢; omega
  have r : Bill w n ((k.move a).out.flatMap (Ref.bits .emit)) := by
    apply Bill.le (flat (n := 1) ?_) (by simp [Kernel.move]; assumption)
    intro i hi
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp hi
    apply signal s
    have := t j b
    simp only [Ref.move]; omega
  exact ((q.add (signal s .guard (x := (k.move a).flag)
    (by simp only [Kernel.move,Ref.move]; omega))).add r).le (by omega)

end Meter
end ExpLUTSaved.Uniform
