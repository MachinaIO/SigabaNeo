import PE.ExpLUT.Dims.Lengths
import PE.GrowingBranchingProgram
import SigabaNeoStd.Circuit.Asymptotic.Parameters

/-!
# Public coordinates for comparing ExpLUT circuits

These dimensions are independent of the submitted code and the chosen kernels.
The address width stays opaque. The rounded ring degree and parser length are
kept as actual integer functions, with their respective two-sided growth laws.
-/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit
open PE.BranchingProgram.Growing
open Dim

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Common dimensions of the public formats. The same definitions are used
to form the symbolic costs and to compute the length of the length bus. -/
def dimensions {α : Type} [Add α] [Mul α] [∀ n : ℕ, OfNat α n]
    (κ b w n k v : α) (name : String) : α :=
  let u := (b + 16) * (κ + 1)
  let mb := 3 * (n * k) + 408 * u
  let c := 2 * k
  let m := 4 * k
  let a := 16 * k * k * k
  let d := 8 * k * k * k
  let j := 2 * b
  let bc := mb + k
  let p := 2 * bc + j * m + κ * c + m + κ * a + b * a + 2
  let t := mb * k
  let cc := bc + j * c + b * d + κ * c + κ * d + c + 1
  let kc := w * bc + w * j * c + c
  let rb := n * k
  let mpk := p * rb
  let msk := mpk + t * rb
  let ct := cc * rb
  let sk := mpk + kc * rb
  let g := 4 * κ + 3
  let x := 8 * κ
  let table := κ * w * b + w
  match name with
  | "b" => b
  | "W" => w
  | "N" => n
  | "K" => k
  | "mb" => mb
  | "fl" => 16 * u
  | "bxB" => 256 * u * u
  | "C2" => c
  | "M4" => m
  | "G4" => 4 * k * k
  | "AD" => a
  | "CD" => d
  | "J2" => j
  | "BC" => bc
  | "Tn" => t
  | "KC" => kc
  | "Lmpk" => mpk
  | "Lmsk" => msk
  | "Lct" => ct
  | "Lsk" => sk
  | "Lx" => x
  | "Lt" => table
  | "Ein" => 2 * g + 2 * mpk + 2 * x + 7
  | "Kin" => 2 * g + 2 * msk + 2 * table + 4
  | "Din" => 2 * g + 2 * sk + 2 * table + 2 * ct + 5
  | "Wl" => v
  | _ => 0

def lengthBits (s κ : ℕ) :=
  let d := dimensions κ (addr s) (2 ^ addr s) (2 ^ ringExp s κ) (modBits s κ) 0
  Nat.clog 2 (d "Ein" + d "Kin" + d "Din") + 1

def coordinates (s κ : ℕ) : String → ℕ
  | "b" => addr s
  | "rotations" => 2 ^ addr s - 1
  | "N" => 2 ^ ringExp s κ
  | "Kpred" => modBits s κ - 1
  | "layers" => κ - 1
  | "Wl" => lengthBits s κ
  | _ => 0

private theorem positive_addr {s : ℕ} (hs : 0 < s) : 0 < addr s :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp; omega)

private theorem unit_order (s : ℕ) : IsTheta (Dim.unit s) ⟨1,0⟩ :=
  (IsTheta.const (show 0 < addr s + 16 by omega)).mul
    (IsTheta.kappa.add (IsTheta.const Nat.one_pos))

private theorem bits_order (s : ℕ) : IsTheta (modBits s) ⟨2,0⟩ :=
  (IsTheta.const (show 0 < 1024 by decide)).mul ((unit_order s).pow 2)

private theorem degree_order (s : ℕ) : IsTheta (fun k => 2 ^ ringExp s k) ⟨4,0⟩ := by
  have h := (IsTheta.kappa.add (IsTheta.const Nat.one_pos)).two_pow_clog
  refine ((IsTheta.const (Nat.two_pow_pos (addr s + 1))).mul (h.pow 4)).congr ?_
  intro k
  rw [ringExp, pow_add _ (addr s + 1), Nat.mul_comm 4, pow_mul]

private theorem length_order {s : ℕ} (hs : 0 < s) : IsTheta (lengthBits s) ⟨0,1⟩ := by
  have b := IsTheta.const (positive_addr hs)
  have w := IsTheta.const (Nat.two_pow_pos (addr s))
  have n := degree_order s
  have k := bits_order s
  have i := IsTheta.kappa
  have c2 := IsTheta.const (show 0 < 2 by decide)
  have c3 := IsTheta.const (show 0 < 3 by decide)
  have c4 := IsTheta.const (show 0 < 4 by decide)
  have c8 := IsTheta.const (show 0 < 8 by decide)
  have rb := n.mul k
  have mb := (c3.mul rb).add ((IsTheta.const (show 0 < 408 by decide)).mul (unit_order s))
  have c := c2.mul k
  have m := c4.mul k
  have a := (((IsTheta.const (show 0 < 16 by decide)).mul k).mul k).mul k
  have d := ((c8.mul k).mul k).mul k
  have j := c2.mul b
  have bc := mb.add k
  have p := ((((((c2.mul bc).add (j.mul m)).add (i.mul c)).add m).add
    (i.mul a)).add (b.mul a)).add c2
  have cc := (((((bc.add (j.mul c)).add (b.mul d)).add (i.mul c)).add (i.mul d)).add c).add
    (IsTheta.const Nat.one_pos)
  have kc := ((w.mul bc).add ((w.mul j).mul c)).add c
  have mpk := p.mul rb
  have msk := mpk.add ((mb.mul k).mul rb)
  have ct := cc.mul rb
  have sk := mpk.add (kc.mul rb)
  have g := (c4.mul i).add c3
  have x := c8.mul i
  have table := ((i.mul w).mul b).add w
  have enc := (((c2.mul g).add (c2.mul mpk)).add (c2.mul x)).add
    (IsTheta.const (show 0 < 7 by decide))
  have key := (((c2.mul g).add (c2.mul msk)).add (c2.mul table)).add c4
  have dec := ((((c2.mul g).add (c2.mul sk)).add (c2.mul table)).add (c2.mul ct)).add
    (IsTheta.const (show 0 < 5 by decide))
  exact (((enc.add key).add dec).clog (by decide)).add (IsTheta.const Nat.one_pos)

private theorem pred_order {f : ℕ → ℕ} {r : Rate} (h : IsTheta f r)
    (hf : ∀ k, 2 ≤ k → 2 ≤ f k) : IsTheta (fun k => f k - 1) r := by
  obtain ⟨c, k₀, hc, h⟩ := h
  refine ⟨c*2, max k₀ 2, by positivity, ?_⟩
  intro k hk
  obtain ⟨hu, hl⟩ := h k (by omega)
  have := hf k (by omega)
  exact ⟨(Nat.sub_le _ _).trans (hu.trans (Nat.mul_le_mul_right _ (by omega))),
    hl.trans (by
      dsimp only
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega))⟩

/-- A single fixed interpretation is shared by every candidate in the search.
The order of the declarations does not break ties. -/
def parametersAt (s : ℕ) (hs : 0 < s) : NandParameters where
  rates := [("b", ⟨0,0⟩), ("rotations", ⟨0,0⟩), ("N", ⟨4,0⟩),
    ("Kpred", ⟨2,0⟩), ("layers", ⟨1,0⟩), ("Wl", ⟨0,1⟩)]
  value := coordinates s
  sound := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact IsTheta.const (positive_addr hs)
    · have : 1 < 2 ^ addr s := Nat.one_lt_two_pow (positive_addr hs).ne'
      exact IsTheta.const (show 0 < 2 ^ addr s - 1 by omega)
    · exact degree_order s
    · exact pred_order (bits_order s) (fun k _ => two_le_modBits s k)
    · exact pred_order IsTheta.kappa (fun _ h => h)
    · exact length_order hs

def parameters : NandParameters := parametersAt width width_pos

end AdvancedCryptography.ExpLUT.Arch.NAND
