import PE.ExpLUT.Practical.CircuitUniformBill
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

open Depth (copy transfer invoke accept test tests equal)
theorem zip {l : List A} {q : A × ℕ} (h : q ∈ l.zipIdx a) :
    q.1 ∈ l ∧ q.2 < a+l.length := by
  obtain ⟨i,e,rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zipIdx]
  simp only [List.length_zipIdx] at e
  exact ⟨List.getElem_mem _,by simp; omega⟩

theorem window {x : Ref} (h : x ∈ Depth.refs a b) : x.addr ≤ a+b := by
  obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
  exact Nat.add_le_add_left (List.mem_range.mp e).le _

theorem load {q : Bin} (h : q ∈ Param.load a x) : q.top ≤ a+x.length := by
  obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
  have := (zip e).2
  simp only [Bin.top,Param.constant]; omega

variable (s : Scale n w)
include s
theorem transfers {l : List Ref} (d : a+l.length ≤ 30*w) (h : ∀ x ∈ l, x.addr ≤ 30*w) :
    Bill w l.length ((copy a l).flatMap Bin.bits) := by
  have e : (copy a l).length = l.length := by simp [copy]
  apply Bill.le (gateList s ?_) e.le
  intro x hx
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,v⟩ := zip m
  have := h _ u
  simp only [Bin.top,transfer]
  omega

theorem call {k : Kernel} {l : List Ref} (u : FitsKernel k n)
    (f : a ≤ 15*w) (g : b ≤ 15*w) (d : l.length ≤ 6*n) (h : ∀ x ∈ l, x.addr ≤ 30*w) :
    Bill w (10*n) ((invoke a b l k).flatMap Bin.bits) := by
  have hp := s.pos
  have hw := s.wide
  obtain ⟨_,_,ga,fl,ou⟩ := u
  rw [invoke,List.flatMap_append,List.flatMap_append,Depth.finish,List.flatMap_cons]
  have x := transfers (n := n) (w := w) (a := b) (l := l ++ [Depth.lit true])
  have x' : Bill w (6*n+1) ((copy b (l ++ [Depth.lit true])).flatMap Bin.bits) := by
    apply Bill.le (x s ?_ ?_) (by simp; omega)
    · simp; omega
    · intro i e
      rcases List.mem_append.mp e with t|t
      · exact h i t
      · have r := List.mem_singleton.mp t
        subst i; exact Nat.zero_le _
  have y : Bill w n ((k.ops.map (Bin.move b)).flatMap Bin.bits) := by
    apply Bill.le (gateList s ?_) (by rwa [List.length_map])
    intro i e
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp e
    have := ga _ m
    simp only [Bin.top,Bin.move] at this ⊢; omega
  have a' : Bill w 1 (accept a (k.flag.move b)).bits := by
    apply gate s
    simp only [Bin.top,accept,Ref.move]; omega
  have b' : Bill w n ((copy (a+1) (k.out.map (Ref.move b))).flatMap Bin.bits) := by
    apply Bill.le (transfers s ?_ ?_) (by rwa [List.length_map])
    · rw [List.length_map]; omega
    intro i e
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp e
    have := ou _ m
    simp only [Ref.move]; omega
  exact ((x'.add y).add (a'.add b')).le (by omega)

theorem compare (e : x.length ≤ 2*n) (f : a ≤ 15*w) (g : b ≤ 15*w) :
    Bill w (3*n) ((equal a b x).flatMap Bin.bits) := by
  have hp := s.pos
  have := s.wide
  apply Bill.le (gateList s ?_) (by simp [equal,tests]; omega)
  intro i e'
  rcases List.mem_cons.mp e' with rfl|q
  · simp only [Bin.top,Param.constant]; omega
  obtain ⟨j,l,rfl⟩ := List.mem_map.mp q
  have := (zip l).2
  simp only [Bin.top,test]; omega

end Meter
end ExpLUTSaved.Uniform
