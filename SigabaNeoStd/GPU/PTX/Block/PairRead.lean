import SigabaNeoStd.GPU.PTX.Block.Scatter

/-! # Packed vector arguments -/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Scalar

variable {M : Mem} {w a u v o : ℕ} {R : Loc → Prop} {e : Env Reg Loc}
  {vs : List ℕ} {name : String}

def paramBytes (name : String) (o w : ℕ) : List Loc :=
  (List.range w).map fun j => .byte name none (o+j)

private theorem cons_param {v : UInt64} {ls : List (List Loc)} {us : List UInt64} {q : ℕ}
    (read : ∀ j, M (.byte name none j) = .num (bits q (8*j) 8))
    (field : q / 2^(8*o) % 2^(8*w) = v.toNat)
    (rest : Reads Param M w ls us) :
    Reads Param M w (paramBytes name o w::ls) (v::us) := by
  refine .cons (by simp [paramBytes]) ?_ (field ▸ Nat.mod_lt _ (by positivity)) ?_ rest
  · intro l hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,_,rfl⟩
  · intro j l hj
    rw [paramBytes,List.getElem?_map] at hj
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.getElem_range,read,subword (by simpa using lt) field]

theorem pair {q : ℕ}
    (hw : w ≤ 8)
    (loc : e.elems (.sp .param) w 2 a = some [paramBytes name o w,paramBytes name (o+w) w])
    (read : ∀ j, M (.byte name none j) = .num (bits q (8*j) 8))
    (fst : q / 2^(8*o) % 2^(8*w) = u)
    (snd : q / 2^(8*(o+w)) % 2^(8*w) = v) :
    VectorAt e Param M (.sp .param) w a [u,v] := by
  have bound : 2^(8*w) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
  have lu : u < 2^64 := fst ▸ (Nat.mod_lt _ (by positivity)).trans_le bound
  have lv : v < 2^64 := snd ▸ (Nat.mod_lt _ (by positivity)).trans_le bound
  have hu : (UInt64.ofNat u).toNat = u :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt lu)
  have hv : (UInt64.ofNat v).toNat = v :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt lv)
  refine ⟨[UInt64.ofNat u,UInt64.ofNat v],by simp only [List.map_cons,List.map_nil,hu,hv],_,loc,?_⟩
  exact cons_param read (fst.trans hu.symm) (cons_param read (snd.trans hv.symm) .nil)

theorem vector_param (h : VectorAt e Param M (.sp .param) w a vs)
    (allow : ∀ l, Param l → R l) (es : List Edit) :
    VectorAt e R (patch M es) (.sp .param) w a vs := by
  obtain ⟨us,eq,ls,loc,read⟩ := h
  refine ⟨_,eq,_,loc,?_⟩
  clear eq loc
  induction read with
  | nil => exact .nil
  | cons size perm lt mem _ ih =>
    refine .cons size (fun l hl => allow _ (perm _ hl)) lt (fun j l hj => ?_) ih
    rw [param_patch es (perm l (List.mem_of_getElem? hj)),mem j l hj]

end PtxSym.Block.Word
