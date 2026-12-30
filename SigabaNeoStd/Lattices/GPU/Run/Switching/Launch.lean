import SigabaNeoStd.Lattices.GPU.Run.Switching.Device

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {m : Mode} (p : Param m) (x : Data) (coins : ByteArray) (L : Layout m)
    (ok : AdmissiblePtxLayout p.params.length (fun i => (x.views p i).size) (fun _ => 8)
      p.sizes (fun _ => 8) p.scratch coins.size [] L)
    (scratch : ℕ → Option (Fin 256)) (outs : Fin 1 → ℕ → Option (Fin 256))

abbrev actual := abiLaunch p.config p.params (x.views p) coins p.sizes p.scratch L scratch outs

include ok in
theorem admitted : (actual p x coins L scratch outs).Admits (decoded m) :=
  admits (sm := 16896) (grid := p.gridX) (threads := 256) (coop := true)
    (signature m) (p.x_eq.symm ▸ p.grid_pos) (p.x_eq.symm ▸ p.small)
    (by decide) (by decide) _ _ _ _ _ _ _ _ ok _ _

private theorem sregs (m : Mode) : (decoded m).sregs = [.ctaid .x,.tid .x,.nctaid .x] := by
  cases m <;> rfl

private theorem start (t : GridId p) :
    Abs (((actual p x coins L scratch outs).prog (decoded m)).env t).start 0
      (initialRegs p t) := by
  let ℓ := actual p x coins L scratch outs
  refine ⟨rfl,rfl,?_⟩
  intro r v hv
  have eq : (((ℓ.prog (decoded m)).env t).start.regs r) =
      (decoded m).sregs[r]?.map (sregOf ℓ.clusters ℓ.block t.1 ((ℓ.prog (decoded m)).env t)) := rfl
  rw [eq,sregs]
  have sm := p.small
  match r with
  | 0 =>
    have h : u t.1.val = v := Option.some.inj hv
    subst v
    change some (t.1.val%p.gridX.toNat) = some (u t.1.val).toNat
    rw [p.x_eq,Nat.mod_eq_of_lt t.1.isLt,toNat_ofNat_lt (by omega)]
  | 1 =>
    have h : u t.2.val = v := Option.some.inj hv
    subst v
    change some (t.2.val%256) = some (u t.2.val).toNat
    rw [Nat.mod_eq_of_lt t.2.isLt,toNat_ofNat_lt (by omega)]
  | 2 =>
    have h : u p.grid = v := Option.some.inj hv
    subst v
    change some p.gridX.toNat = some (u p.grid).toNat
    rw [p.x_eq,toNat_ofNat_lt (by omega)]
  | _ + 3 => cases hv

private theorem sharedDecl (m : Mode) :
    ((decoded m).vars 16896).vars.filter (·.space == .shared) =
    [⟨"smem",.shared,1024,16896,16,[]⟩] := by cases m <;> rfl

include ok in
theorem device : Device p ((actual p x coins L scratch outs).prog (decoded m)) x L := by
  let ℓ := actual p x coins L scratch outs
  have adm := admitted p x coins L ok scratch outs
  refine ⟨fun _ => rfl,?_,⟨fun _ => rfl,fun _ => rfl⟩,?_,start _ _ _ _ _ _,
    ?_,?_,?_,fun i => ⟨(ok.in_bounds i).1,(ok.in_bounds i).2.1⟩,
    ⟨(ok.out_bounds 0).1,(ok.out_bounds 0).2.1⟩⟩
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro c i
    cases m <;> rfl
  · intro t
    exact Block.view (cfg := p.config) (signature m) p.params (x.views p) coins p.sizes p.scratch
      L ok scratch outs adm _ _
  · intro t
    exact Coop.heap (cfg := p.config) (signature m) p.params (x.views p) coins p.sizes p.scratch
      L ok scratch outs adm _ _
  · intro t
    exact Shared.only (d := decoded m) (ℓ := ℓ) (sharedDecl m) rfl (by decide)

end SigabaNeo.Lattices.GPU.Switching
