import SigabaNeoStd.Lattices.GPU.Run.Concat.Start

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

def coordRegs (t : Id p) : SymRegs :=
  [(29,u (cell t).row),(34,u (cell t).col),(13,u (k t)),(36,descPtr t)]

theorem divide (D : Device p P L f) (h : Abs s 26 (divideRegs t)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 37 (coordRegs t) := by
  obtain ⟨hz,hy,hc,_⟩ := small t
  have ec := low32_ofNat hc
  have ey := low32_ofNat hy
  have iy : (u (y t)).toNat = y t := toNat_ofNat_lt (by omega)
  have ic : (u (shape t).cols).toNat = (shape t).cols := toNat_ofNat_lt (by omega)
  have cp : 0 < (shape t).cols := p.cols _
  let ρ := [(31,u (y t)),(30,u (shape t).cols)] ++ divideRegs t
  obtain ⟨a,r,ha⟩ := taken (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) h (D.codeEq t)
    (dest := 29) (p := 28) (v := 1) rfl rfl (by decide)
  obtain ⟨b,r',hb⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) ha (D.codeEq t) (D.window t)
    2 [] ρ rfl ⟨congrArg some ey,congrArg some ec,by live⟩
  obtain ⟨c,step,hc'⟩ := unsigned (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) hb (D.codeEq t)
    true 32 32 31 30 (u (y t)) (u (shape t).cols) rfl rfl rfl
    (by omega) (by omega) (by omega)
  have eq := div_word hy hc
  have er : u (y t) - low32 (u (y t) / u (shape t).cols)*u (shape t).cols =
      u (cell t).col := by rw [eq,Raw.rem_word];rfl
  obtain ⟨a',last,ha'⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) hc' (D.codeEq t) (D.window t)
    5 [] (coordRegs t) rfl ⟨congrArg some eq,congrArg some er,by live⟩
  exact ⟨_,r.before (r'.before (step.before last)),ha'⟩

end SigabaNeo.Lattices.GPU.Concat
