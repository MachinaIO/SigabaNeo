import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.LastInput

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 52000
set_option maxHeartbeats 6000000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def sourceBase (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) :=
  u (L.inAddrs (Mode.down add).src) + shl64
    ((shl64 (wide (u (p.row t.1)) (u (p.l+1)) + u (p.col t.1)) 13 |||
      u (2048*(t.1.val%4))) + u t.2) 3

def sourceWord (p : Param (.down add)) (x : Data) (c i : ℕ) :=
  x.src (8192*sourceIndex p c+Tile.line.pos c i)

def baseWord (p : Param (.down add)) (x : Data) (c i : ℕ) :=
  x.quad (8192*baseIndex p c+Tile.line.pos c i)

variable {M : Mem}

theorem readSource (D : Device p P x L) (mem : Stable P M) (t : GridId p) (r : Fin 8) :
    Load (P.env t) (uses .line t.1) M .generic 8 (off (sourceBase p L t) (2048*r.val)).toNat
      (sourceWord p x t.1 (pid t.2 r)).toNat := by
  have hr := p.row_le t.1
  have hl := p.l_small
  have h := (bounds p t.1).1
  have ht : p.row t.1*(p.l+1)+p.col t.1 < 2^50 := by unfold sourceIndex at h;omega
  have b := base_address (show sourceIndex p t.1 < 2^32 by
    have he : p.l < 2^30 := p.cols_le
    omega) t.1 t.2
  rw [low32_ofNat (by omega)] at b
  have eq : sourceBase p L t =
      address (u (L.inAddrs (Mode.down add).src)) (8192*sourceIndex p t.1+Tile.line.pos t.1 t.2) := by
    rw [sourceBase,wide_eq (by omega) (by omega),← UInt64.ofNat_add,shift8192 ht]
    unfold sourceIndex at b
    rw [b];rfl
  rw [eq,line_pos]
  have hi := Tile.line.pos_lt t.1 (pid8_lt t.2 r.isLt)
  have bound : 8192*sourceIndex p t.1+Tile.line.pos t.1 (pid t.2 r) < p.srcLen := by
    change _ < 8192*(2*(p.l+1));omega
  exact D.source mem t bound (fun _ => Or.inl)

theorem readQuad (D : Device p P x L) (mem : Stable P M) (t : GridId p) (r : Fin 8) :
    Load (P.env t) (uses .line t.1) M .generic 8
      (off (quadBase p L t + shl64 (u t.2) 3) (2048*r.val)).toNat
      (baseWord p x t.1 (pid t.2 r)).toNat := by
  have eq : quadBase p L t + shl64 (u t.2) 3 =
      address (u (L.inAddrs (quad add))) (8192*baseIndex p t.1+Tile.line.pos t.1 t.2) := by
    rw [quadBase,address,shift8 (by omega),UInt64.add_assoc,← UInt64.ofNat_add,← Nat.mul_add,
      Nat.add_assoc];rfl
  rw [eq,line_pos]
  have h := (bounds p t.1).2
  have hi := Tile.line.pos_lt t.1 (pid8_lt t.2 r.isLt)
  have bound : 8192*baseIndex p t.1+Tile.line.pos t.1 (pid t.2 r) < 8192*(3*p.l) := by omega
  exact D.read mem t (quad add) (v := x.quad) rfl bound (fun _ => Or.inl)

def quotient (p : Param (.down add)) (x : Data) (c i : ℕ) :=
  let j := p.col c
  let q := p.q j
  let op := machine false
  let prod := op.mul q (p.localFwd x c i) (p.limb j 8) (p.limb j 9)
  let sum := op.add q prod (sourceWord p x c i)
  op.mul q sum (p.limb j 6) (p.limb j 7)

def finalWord (p : Param (.down add)) (x : Data) (c i : ℕ) :=
  let v := quotient p x c i
  if add then (machine false).add (p.q (p.col c)) (baseWord p x c i) v else v

theorem add_comm (q a b : UInt64) : Matrix.add q a b = Matrix.add q b a := by
  rw [Matrix.add,UInt64.add_comm,Matrix.add]

theorem finalWord_eq (p : Param (.down add)) (x : Data) (c i : ℕ) :
    finalWord p x c i = p.result x c i := by
  simp only [finalWord,quotient,machine_eq,raw]
  rw [add_comm _ _ (sourceWord p x c i)]
  cases add
  · rfl
  · rw [ite_eq_left (by rfl),add_comm];rfl

def beforeFlag (p : Param (.down add)) (x : Data) (L : Layout (.down add)) (t : GridId p) :=
  (3685,sourceBase p L t)::(3697,quotient p x t.1 t.2)::outputSeed p L t

def remaining (p : Param (.down add)) (x : Data) (t : GridId p) :=
  let base := fun i => if add then [baseWord p x t.1 i] else []
  base t.2 ++ (List.range 8).tail.flatMap fun r =>
    let i := pid t.2 r
    [p.localFwd x t.1 i,sourceWord p x t.1 i] ++ base i

theorem lead (D : Device p P x L) (mem : Stable P M)
    (data : holds "smem" .line t.1 (p.localFwd x t.1) M) (hs : Abs s 4009 (outputRegs p L t)) :
    ∃ a, Lane P t (uses .line t.1) M (record M 6 (p.output x)) s a blank ∧
      Abs a 4036 (beforeFlag p x L t) := by
  have rd := sharedLine (t := t) D data
  have src := readSource D mem t
  refine straight hs (D.codeEq t) (D.window t) 27
    [p.localFwd x t.1 t.2,sourceWord p x t.1 t.2] (beforeFlag p x L t) rfl ?_
  ptx_trace And.intro (rd 0) <| And.intro (src 0) <| expect (beforeFlag p x L t)

theorem save (D : Device p P x L) (M : Mem) (t : GridId p) (r : Fin 8) :
    Store (P.env t) (record M 6 (p.output x)) .generic 8
      (off (outBase L p t) (2048*r.val)).toNat (finalWord p x t.1 (pid t.2 r)).toNat
      (globalCell .line 6 t.1 (pid t.2 r)) :=
  saveLast D M t r (finalWord p x t.1 (pid t.2 r)) (finalWord_eq p x _ _)

end Down

end SigabaNeo.Lattices.GPU.Switching
