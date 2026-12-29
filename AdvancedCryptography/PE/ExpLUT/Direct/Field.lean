import PE.ExpLUT.Direct.FieldParse

/-! Correctness of all three Field outputs at the component boundary. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000


open Ops

theorem length_input {n v l : Nat} (u : List Nat) (tail : Bus) :
    Holds (portIn n 1 u (portIn 1 v [l] tail)) n v l := by
  intro i hi
  rw [portIn,Nat.mul_one,append_right]
  simpa [List.getD] using portIn_at [l] tail (by decide : 0<1) hi

theorem one_output {w off a : Nat} {y : Bus} (h : Holds y off w a) :
    portOut 1 w y off = [a%2^w] := by
  rw [portOut_map (fun _ => a)]
  · rfl
  intro j hj i hi
  rw [show j=0 by omega,Nat.zero_mul,Nat.add_zero,h i hi]

theorem flag_output (y : Bus) (p : Nat) : portOut 1 1 y p = [(y p).toNat] := by
  simp [portOut,List.range_one,bits]

theorem Frames.Written.ports {m v : Nat} {y : Bus} {r : Option (List Bool)}
    (h : Written m v y r) :
    [portOut m 1 y,portOut 1 v y m,portOut 1 1 y (m+v)] =
      match (generalizing := false) r with
      | some f => [fit m (bitsToNats f),[f.length % 2^v],[1]]
      | none => [zeros m,[0],[0]] := by
  let bs := r.getD []
  have he : fit m (bitsToNats bs) = bitsToNats ((bs ++ List.replicate m false).take m) := by
    simp [fit,bitsToNats,List.map_take]
  have ho : portOut m 1 y = fit m (bitsToNats bs) := by
    rw [he]
    apply portOut_bits (by simp)
    intro i hi
    rw [Nat.zero_add,h.data i hi,stream_take,ite_eq_left hi,stream_append]
    by_cases hb : i < bs.length
    · rw [append_left hb]
    · rw [stream_after (Nat.le_of_not_lt hb : bs.length ≤ i)]
      simp [append,hb,stream,List.getD,show i-bs.length<m by omega]
  rw [ho,one_output h.size,flag_output,h.accept]
  cases r <;> simp [bs,fit,zeros,bitsToNats]

theorem kernel_Field : HasKernel Field 6 := by
  intro ps hl
  match ps,hl with
  | [n,v,count,j,m,exact],_ =>
    refine ⟨⟨field n v count j m exact,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,a,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : u.length = n ∧ ∀ b ∈ u, b < 2 := hx.2 _ List.mem_cons_self
    have ha : a.length = 1 ∧ ∀ b ∈ a, b < 2^v := hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp ha.1
    let x := portIn n 1 u (portIn 1 v [l] (stream cs))
    let y := (field n v count j m exact).run x
    change some [portOut m 1 y,portOut 1 v y (0+m*1),portOut 1 1 y (0+m*1+1*v)] =
      some (match field? count j m exact ((natsToBits (fit n u)).take l) with
        | some f => [fit m (bitsToNats f),[f.length % 2^v],[1]]
        | none => [zeros m,[0],[0]])
    rw [fit_of_length hu.1,Nat.zero_add,Nat.mul_one,Nat.one_mul]
    exact congrArg some (Frames.field_correct count j m exact (ha.2 l List.mem_cons_self)
      (by simp [natsToBits,hu.1]) (bitPort_at _ hu.1 hu.2) (length_input u (stream cs))).ports

end AdvancedCryptography.ExpLUT.Arch.NAND
