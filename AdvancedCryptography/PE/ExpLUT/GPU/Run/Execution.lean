import PE.ExpLUT.GPU.Run.Values
import PE.ExpLUT.GPU.Decode.ExplutDigit
import SigabaNeoStd.GPU.PTX.Block.Independent
import SigabaNeoStd.GPU.PTX.Block.Warps

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

/-! One CTA of 256 lanes. The different planes use distinct allocation
indices. The two stores of a lane cannot alias any other lane's stores. -/

abbrev Id := Threads 1

def writes (i : ℕ) := written [bytes 6 (4*i) 4, bytes 7 (4*i) 4]

theorem free (i : ℕ) (l : Loc) : writes i l → ¬ro 2 l := by
  rintro (⟨j,_,rfl⟩|⟨j,_,rfl⟩|h)
  · simp [Block.ro,isWritableAllocIdx]
  · simp [Block.ro,isWritableAllocIdx]
  · exact False.elim h

theorem unique (t u : Id) (l : Loc) (h : writes t.2 l) (k : writes u.2 l) : t = u := by
  apply Prod.ext (Subsingleton.elim _ _)
  apply Fin.ext
  rcases h with h|h|h <;> rcases k with k|k|k <;> first
    | exact bytes.unique h k
    | exact False.elim h
    | exact False.elim k
    | obtain ⟨_,_,rfl⟩ := h; obtain ⟨_,_,eq⟩ := k; cases eq

structure Device (P : Machine Id) (L : Layout) (x y : Plane) : Prop where
  codeEq : ∀ t, (P.env t).code = explutDigit_kernel.body
  window : ∀ t, (P.env t).window = 0
  start : ∀ t, Abs (P.env t).start 0 [(0,u t.2.val)]
  view : ∀ t, View (P.env t) P.init L [] (inputs x y) sizes

variable {P : Machine Id} {L : Layout} {x y : Plane}

private theorem stride (i : Fin 256) {s : ℕ} (hs : s < 2^32) :
    wide (u i) (u s) = u (s*i.val) := by
  have hi : i.val < 2^32 := by omega
  rw [wide,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hs,Nat.mul_comm]

theorem run (D : Device P L x y) (t : Id) :
    ∃ z, Lane P t (ro 2) P.init (results P.init 0 (outputs x y))
        (P.env t).start z (writes t.2) ∧ z.pc = (P.env t).code.length ∧ z.fault = false := by
  have v := D.view t
  have r₁ := read16 v t.2.isLt 0 x rfl
  have r₂ := read16 v t.2.isLt 1 y rfl
  have w₁ := write32 v (outs := outputs x y) (base := P.init) (status := 0) 0
    (f := plane x y 65537) rfl rfl t.2.isLt (congrArg low32 (first (x t.2) (y t.2)))
  have w₂ := write32 v (outs := outputs x y) (base := P.init) (status := 0) 1
    (f := plane x y 786433) rfl rfl t.2.isLt (congrArg low32 (second (x t.2) (y t.2)))
  unfold addPtr at r₁ r₂ w₁ w₂
  rw [← stride t.2 (s := 2) (by decide)] at r₁ r₂
  rw [← stride t.2 (s := 4) (by decide)] at w₁ w₂
  obtain ⟨a,h,ha⟩ := block (R := ro 2) (M := P.init) (N := results P.init 0 (outputs x y))
    (D.start t) (D.codeEq t) (D.window t) 34
    [u L.inViewsDescAddr,u L.outViewsDescAddr,u (L.inAddrs 0),u (L.inAddrs 1),
     widen (x t.2),widen (y t.2),u (L.outAddrs 0),u (L.outAddrs 1)]
    [bytes 6 (4*t.2.val) 4,bytes 7 (4*t.2.val) 4] [] rfl (free t.2)
    ⟨v.p1,v.p2,v.input 0,v.input 1,r₁,r₂,v.output 0,w₁,v.output 1,w₂,trivial⟩
  have last : (P.env t).code[a.pc]? = some (none,.exit) := by rw [D.codeEq,ha.2.1];rfl
  exact ⟨_,h.after (Lane.exit ha.1 last) (free t.2),rfl,ha.1⟩

theorem executes (D : Device P L x y) (zero : ∀ j < 4, P.init (.heap 5 j) = .num 0) :
    Executes P sizes 0 (outputs x y) := by
  choose stop run' halt using run D
  let z : State Id := ⟨stop,results P.init 0 (outputs x y)⟩
  have per : Spec P (fun _ => True) 0 (ro 2) (fun l => ∃ t : Id, writes t.2 l) (initial P) z :=
    lanes id (fun t => writes t.2) (by simp) Function.injective_id (fun _ => Iff.rfl)
      (fun t => free t.2) unique run' (fun t _ => .inl (halt t).1)
  refine per.readback D.codeEq rfl ?_ halt zero ?_ (fun _ _ => rfl) ?_
  · rintro l ⟨t,⟨j,_,rfl⟩|⟨j,_,rfl⟩|h⟩
    · rfl
    · rfl
    · exact False.elim h
  · intro i
    fin_cases i <;> simp [outputs,sizes]
  · intro i j hj h
    change j < 1024 at hj
    exfalso
    apply h
    refine ⟨(0,⟨j/4,by omega⟩),?_⟩
    fin_cases i
    · exact .inl ⟨j%4,by omega,by simp [Nat.div_add_mod]⟩
    · exact .inr (.inl ⟨j%4,by omega,by simp [Nat.div_add_mod]⟩)

theorem signature : Signature explutDigit_prog.decoded "explut_digit_mul" 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem terminates (x y : Plane) (coins : ByteArray) :
    Block.semantics.Terminates explutDigit_prog (some config) [] 2 2 (inputs x y)
      (fun _ => 8) coins sizes (fun _ => 8) 0 [] 0 (outputs x y) := by
  refine ⟨config,rfl,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro L ok scratch outs
  let ℓ := abiLaunch config [] (inputs x y) coins sizes 0 L scratch outs
  have adm : ℓ.Admits explutDigit_prog.decoded :=
    admits (grid := 1) (threads := 256) (sm := 0) (coop := false) signature
      (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ ok _ _
  refine ⟨adm,executes (P := ℓ.prog explutDigit_prog.decoded) (L := L)
    ⟨fun _ => rfl,?_,?_,?_⟩ ?_⟩
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro t
    refine ⟨rfl,rfl,?_⟩
    intro r v hv
    match r with
    | 0 =>
      have h : u t.2.val = v := Option.some.inj hv
      subst v
      change some (t.2.val%256) = some (u t.2.val).toNat
      rw [Nat.mod_eq_of_lt t.2.isLt,toNat_ofNat_lt (by omega)]
    | _+1 => cases hv
  · intro t
    exact Block.view (cfg := config) signature [] (inputs x y) coins sizes 0 L ok scratch outs adm _ _
  · intro j hj
    change ℓ.init explutDigit_prog.decoded (.heap 5 j) = _
    simp only [KLaunch.init,Loc.init,ℓ,abiLaunch,List.append_assoc,List.cons_append,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,hj,↓reduceIte]
    rfl

end AdvancedCryptography.ExpLUT.GPU
