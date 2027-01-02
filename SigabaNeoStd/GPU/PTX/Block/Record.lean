import SigabaNeoStd.GPU.PTX.Block.Word
import SigabaNeoStd.GPU.PTX.Block.Layout

/-! # Loads at runtime offsets within parameter records -/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

def Window (e : Env Reg Loc) (M : Mem) (base size align q : ℕ) :=
  ∀ {o w v : ℕ}, 0 < w → align % w = 0 → o % w = 0 → o+w ≤ size →
    q / 2^(8*o) % 2^(8*w) = v →
    Load e Param M (.sp .param) w (base+o) v

theorem window {ℓ : KLaunch} {d : KDecoded} {name : String} {c t base size align q : ℕ}
    {M : Mem} {pre post : List Var}
    (vars : (d.vars ℓ.dyn).vars.filter (·.space == .param) =
      pre ++ (⟨name,.param,base,size,align,[]⟩ : Var)::post)
    (earlier : ∀ v ∈ pre, v.base+v.size ≤ base)
    (read : ∀ j, M (.byte name none j) = .num (bits q (8*j) 8)) :
    Window (ℓ.env d c t) M base size align q := by
  intro o w v hw ha ho hb hv
  refine param (name:=name) (o:=o) (fun _ => id) ?_ read hv
  have loc (j a : ℕ) (hj : j < w) (hx : align%a = 0) (hy : (o+j)%a = 0) :
      (ℓ.env d c t).locate (.sp .param) a (base+o+j) = some (.byte name none (o+j)) := by
    change (d.vars ℓ.dyn).locate c t .param _ _ = _
    unfold Vars.locate
    rw [vars]
    clear vars
    induction pre with
    | nil =>
      simp [show base ≤ base+o+j by omega,
        show base+o+j < base+size by omega,hx,show base+o+j-base = o+j by omega,hy]
    | cons v vs ih =>
      have le := earlier v (.head _)
      simp only [List.cons_append,List.findSome?_cons]
      rw [ite_eq_right (by simp [show ¬base+o+j < v.base+v.size by omega])]
      exact ih (fun _ h => earlier _ (.tail _ h))
  exact elems (loc 0 w hw ha ho) (fun j hj => loc j 1 hj (Nat.mod_one _) (Nat.mod_one _))

end PtxSym.Block.Word
