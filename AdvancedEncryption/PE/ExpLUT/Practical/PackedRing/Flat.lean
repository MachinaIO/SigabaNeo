import PE.ExpLUT.Practical.PackedRing.Layout

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {p c l w f : ℕ} {x : Memory} {A : Model big}

def transform (big inv : Bool) (x : Memory) :=
  store big (fun p => (if inv then intt else ntt) (read big x p))

def tile (big : Bool) (w : ℕ) (op : Buffer → ℕ → Buffer) (x : Memory) :=
  store false (fun r => op (read big x (r/w)) (r%w))

def projectTile (first : Option ℕ) (w : ℕ) (x : Memory) :=
  tile true w (fun v d => project v (first.map (·+d))) x

def digitTile (f w : ℕ) (x : Memory) :=
  tile false w (fun v d => digits v (f+d)) x

theorem tile_at (op : Buffer → ℕ → Buffer) (hd : d < w) (ht : t < 15) :
    tile big w op x (dst w a d t) =
    op (fun m => read big x (a/N) m) d (tower false t) (a%N) := by
  rw [dst_eq,tile,store_at _ _ ht (Nat.mod_lt a (by decide)),
    (unflatten _ hd).1,(unflatten _ hd).2]

theorem Enc.batch (hx : Enc big (read big x p) A) :
    Spectrum big (read big (transform big false x) p) A :=
  Spectrum.store (x := fun p => ntt (read big x p)) hx.forward

theorem Spectrum.batch (hx : Spectrum big (read big x p) A) :
    Enc big (read big (transform big true x) p) A :=
  Enc.store (x := fun p => intt (read big x p)) hx.inverse

theorem Enc.tile {B : Model false} {op : Buffer → ℕ → Buffer} (hd : d < w)
    (h : Enc false (op (read big x p) d) B) :
    Enc false (read false (PackedRing.tile big w op x) (flatten w p d)) B := by
  apply Enc.store
  rw [(unflatten _ hd).1,(unflatten _ hd).2]
  exact h

theorem Enc.projectBatch {B : Compact.Big calendar} (hx : Enc true (read true x p) B)
    (hf : f+w ≤ 30) (hd : d < w) :
    Enc false (read false (projectTile (some f) w x) (flatten w p d))
      (Compact.dc calendar B (f+d)) :=
  Enc.tile (op := fun v d => project v ((some f).map (·+d))) hd (hx.dc (d := f+d) (by omega))

theorem Enc.downBatch {B : Compact.Big calendar} (hx : Enc true (read true x p) B) :
    Enc false (read false (projectTile none 1 x) p) (Practical.down calendar B) := by
  have h := Enc.tile (op := fun v _ => project v none) (x := x) (p := p)
    (big := true) (w := 1) (d := 0) (by decide) hx.down
  rw [show flatten 1 p 0 = p by simp [flatten]] at h
  exact h

theorem Enc.digitBatch {B : Compact.R calendar} (hx : Enc false (read false x p) B)
    (hf : f+w ≤ 30) (hd : d < w) :
    Enc false (read false (digitTile f w x) (flatten w p d))
      (Compact.dec calendar (f+d) B) :=
  Enc.tile (op := fun v d => PackedRing.digits v (f+d)) hd (hx.digits (by omega))

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
