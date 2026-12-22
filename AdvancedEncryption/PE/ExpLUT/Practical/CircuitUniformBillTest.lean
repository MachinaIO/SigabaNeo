import PE.ExpLUT.Practical.CircuitUniformBillScan
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Portable Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

variable (s : Scale n w)
include s

theorem copies {p : Addr} {d : ℕ → Addr} (z : addr p r j + m ≤ 30*w)
    (h : ∀ i < m, addr (d i) r j ≤ 30*w) :
    Bill w m (render (Portable.blit m p d) r j) := by
  unfold Portable.blit
  rw [render,List.flatMap_assoc]
  apply Bill.le (flat (n := 1) ?_) (by simp)
  intro i hi
  have l := List.mem_range.mp hi
  have := h i l
  change Bill w 1 (render (op _ _ _ _) r j)
  rw [render_op,addr_plus]
  apply gate s
  simp only [Bin.top]; omega

theorem choose {q : Ref} (u : q.addr ≤ n) (l : i < n) (h : m ≤ n)
    (e : a ≤ 10*w) : Bill w 3
      (((Portable.choose m q i).map (Bin.move a)).flatMap Bin.bits) := by
  have p := s.pos
  have b := s.wide
  apply Bill.le (gateList s ?_) (by simp [Portable.choose])
  intro x hx
  obtain ⟨z,v,rfl⟩ := List.mem_map.mp hx
  simp only [Portable.choose,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl <;>
    simp only [whenTrue,whenFalse,Ref.move,Bin.move,Bin.top,base] <;> omega

theorem attempt {q : Probe} (h : FitsProbe q n) (u : m ≤ n) (v : k ≤ n)
    (l : x.length ≤ n) (p : Addr) (d : addr p r j ≤ 10*w) :
    Bill w (5*n) (render ((Portable.attempts m k x q).flatMap (atBase p)) r j) := by
  have h₁ := s.wide
  have h₂ := s.pos
  obtain ⟨c,g,o,refs⟩ := h
  rw [render_base,attempts,List.map_append,List.flatMap_append]
  have f : Bill w (2*n) ((((Param.load (m+k+1) x ++ q.1).map (Bin.move (base m))).map
      (Bin.move (addr p r j))).flatMap Bin.bits) := by
    apply Bill.le (gateList s ?_) (by simp [Param.load]; omega)
    intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have z' : z.top ≤ 4*n := by
      rcases List.mem_append.mp hz with hx|hx
      · exact (load hx).trans (by omega)
      · exact (g _ hx).trans (by omega)
    simp only [Bin.top,Bin.move,base] at z' ⊢
    omega
  rw [List.map_flatMap,List.flatMap_assoc]
  apply Bill.le (f.add (flat (n := 3) ?_)) (by rw [List.length_zipIdx]; omega)
  intro b hb
  obtain ⟨j,a⟩ := zip hb
  exact choose s (refs _ j) (by omega) u d

theorem ending {q : Kernel} (h : FitsKernel q n) (u : m ≤ n) (v : k ≤ n)
    (l : x.length ≤ n) (p : Addr) (d : addr p r j ≤ 10*w) :
    Bill w (4*n) (render (finish p (Param.install m k x q)) r j) := by
  have h₁ := s.wide
  have h₂ := s.pos
  rw [Param.finish_install,render_append,Param.seed,render_base,render_finish]
  have f : Bill w n (((Param.load (m+k+1) x).map (Bin.move (addr p r j))).flatMap Bin.bits) := by
    apply Bill.le (gateList s ?_) (by simp [Param.load]; assumption)
    intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have := load hy
    simp only [Bin.move,Bin.top] at this ⊢
    omega
  exact (f.add (cap s h _ (by omega))).le (by omega)

theorem onceBill {q : Block} (h : FitsBlock q n) (l : x.length ≤ n) :
    Bill w (7*n) (unfoldBook (q.call x).1 (q.call x).2) := by
  have h₁ := s.wide
  have h₂ := s.pos
  obtain ⟨u,v,e⟩ := h
  simp only [Block.call,once,unfoldBook,List.range_zero,List.reverse_nil,List.flatMap_nil,
    List.append_nil,render_pre,addr_shift,Nat.mul_zero,Nat.add_zero]
  exact ((reader s _ _ (by omega)).add (ending s e u v l _ (by simp))).le (by omega)

end Meter
end ExpLUTSaved.Uniform
