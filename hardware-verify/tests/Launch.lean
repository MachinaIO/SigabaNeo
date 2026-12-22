import SigabaNeoHardware.PTX
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX

namespace Launch

def source := ".version 8.0\n.target sm_80\n.address_size 64\n.visible .entry zero(" ++
  ".param .u64 a, .param .u64 b, .param .u64 c, .param .u64 d, .param .u64 e, " ++
  ".param .u64 f) { ret; }\n"

def art : BackendArtifact := ⟨.ptx, "zero", source.toUTF8⟩

#guard (decodePtx art).isSome

-- This checks authorization over the entire rectangle, independently of execution.
def fits (p : ℕ × ℕ) := p.1 ≤ 7 ∧ 1 ≤ p.2 ∧ p.2 ≤ 16

def abi (_ : ℕ × ℕ) : AbiLayout Unit Unit where
  numInputs := 0
  numOutputs := 0
  paramCount := 2
  inSizes := Fin.elim0
  outSizes := Fin.elim0
  inAligns := Fin.elim0
  outAligns := Fin.elim0
  scratchBytes := 0
  coinBytes := 0
  aligns_valid := ⟨fun i => i.elim0, fun i => i.elim0⟩
  aliases_compat := by simp
  footprint_fits := by simp
  encodeIn := fun _ => Fin.elim0
  encodeIn_len := fun _ i => i.elim0
  encodeIn_inj := fun _ _ _ => Subsingleton.elim _ _
  encodeOut := fun _ => Fin.elim0
  encodeOut_len := fun _ i => i.elim0
  decodeVal := fun _ => some ()
  decode_encode := fun _ => rfl

def params (p : ℕ × ℕ) := [UInt64.ofNat p.1, UInt64.ofNat p.2]
def cfg (p : ℕ × ℕ) : Option PtxLaunchConfig :=
  some ⟨UInt32.ofNat p.2, 1, 1, 1, 1, 1, 0, false⟩
def one : AffineFormula := ⟨1,0,0⟩
def zero : AffineFormula := ⟨0,0,0⟩
def len : AffineFormula := ⟨0,0,1⟩
def spec : TileRangeProfileSpec :=
  ⟨0,7,1,16,0,0,[],[⟨0,1,0⟩,len],[],[],[],[],zero,zero,
    some ⟨len,one,one,one,one,one,zero,false⟩⟩

theorem matchesTiles : MatchesTileRangeSpec (In := fun _ => Unit) (Out := fun _ => Unit)
    fits abi params cfg Prod.mk spec := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro start size _ upper lower limit
  refine ⟨⟨upper,lower,limit⟩, ⟨()⟩, ?_⟩
  simp [abi, params, cfg, spec, len, one, zero, AffineFormula.evalU64,
    AffineFormula.evalU32, AffineFormula.evalNat]

def tiles : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    fits abi params cfg := .tileRange spec Prod.mk matchesTiles

end Launch
