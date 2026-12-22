import ExpLUT.InitRingResults

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Compact16

/-- Simultaneous lifting of arbitrary tower residues. This construction
is used only in the specification. It does not precede the Setup grid. -/
def join (a : Tables) (len q : Nat) (x : Nat → Nat) : ZMod q :=
  ∑ i : Fin len,
    let d := q/a.q i
    (d : ZMod q) * (((d : ZMod (a.q i))⁻¹).val : Nat) * (x i : ZMod q)

theorem join_mod {a : Tables} {len q t : Nat} (hp : 0 < q) (hq : 0 < a.q t)
    (ht : t < len) (hd : a.q t ∣ q) (hc : Nat.Coprime (q/a.q t) (a.q t))
    (ho : ∀ d < len, d ≠ t → a.q t ∣ q / a.q d) (x : Nat → Nat) :
    ((join a len q x).val : ZMod (a.q t)) = (x t : ZMod (a.q t)) := by
  let _ : NeZero (a.q t) := ⟨hq.ne'⟩
  rw [← residue hd _ hp,join,map_sum,Finset.sum_eq_single (⟨t,ht⟩ : Fin len)]
  · dsimp only
    rw [map_mul,map_mul,map_natCast,map_natCast,map_natCast,ZMod.natCast_zmod_val,
      ZMod.coe_mul_inv_eq_one _ hc,one_mul]
  · intro d _ ne
    dsimp only
    rw [map_mul,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr
      (ho d d.isLt fun he => ne (Fin.ext he)),zero_mul,zero_mul]
  simp

def reconstruct (a : Tables) (l : Nat) (r : Raw) : Columns a l where
  left k j := join a l (smallMod a l) fun t => r.left k t j
  raw i j := join a (2*l) (a.aux l * smallMod a l) fun t => r.anchor i t j

end Compact16

namespace Fixtures
open Compact16 Replay LachesisReplayLink
variable {b : Bool} {p : Dense.Plan} {m : Bytes} {steps : Nat} {r : Raw}

def Q (b : Bool) := fixture.aux (setupMode b).L * smallMod fixture (setupMode b).L

theorem full_coprime : ∀ b : Bool, ∀ t : Fin (2*(setupMode b).L),
    Nat.Coprime (Q b / fixture.q t) (fixture.q t) ∧
      ∀ d : Fin (2*(setupMode b).L), d.val ≠ t.val → fixture.q t ∣ Q b / fixture.q d := by
  decide +kernel

theorem reconstructed {w : Words}
    (hw : Inputs (setupMode b).L (setupMode b).rows w fixture r) :
    Source fixture (setupMode b).L (setupMode b).rows
      (reconstruct fixture (setupMode b).L r) r := by
  have h := crt b
  constructor
  · intro k _ t ht j _
    exact (join_mod h.nonzero (h.size t (by omega)) ht (h.low t ht)
      (h.unit t ht) (h.other t ht) (fun v => r.left k v j)).symm
  intro i hi j hj t ht
  have hd : fixture.q t ∣ Q b := by
    by_cases low : t < (setupMode b).L
    · exact dvd_mul_of_dvd_right (h.low t low) _
    exact dvd_mul_of_dvd_left (h.high t ht (by omega)) _
  obtain ⟨hc,ho⟩ := full_coprime b ⟨t,ht⟩
  have hz := join_mod (Nat.mul_pos h.aux h.nonzero) (h.size t ht) ht hd hc
    (fun d hdt => ho ⟨d,hdt⟩) (fun v => r.anchor i v j)
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hw.anchor i hi t ht j hj).2] at hv
  rw [← Int.natCast_emod]
  exact congrArg (fun x : Nat => (x : Int)) hv.symm

/-- A finite-ring specification for every valid Setup memory image,
without an existence or consistency premise on CRT representatives. -/
theorem finite_entry
    (code : codeReady (setupMode b) (p.kernel .setup))
    (check : setupCheck b (p.kernel .setup).body.toArray)
    (budget : ceiling (setupMode b) ≤ p.fuel)
    (init : Input (setupMode b) p.toLayout steps m)
    (hw : Inputs (setupMode b).L (setupMode b).rows
      (actual (setupMode b) p steps .setup m).input fixture r) :
    let s := (setupMode b).shape steps
    let g := actual (setupMode b) p steps .setup m
    ∃ u, SegmentRun p s (Dense.stageJobs s .setup) m u ∧
      FiniteSetup g u fixture (reconstruct fixture (setupMode b).L r) r ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,run,_,_,st,sn,all⟩ := setup_entry code check budget init hw
  exact ⟨u,run,all _ (reconstructed hw),st,sn⟩

end Fixtures
end ExpLUT.InitPTX.Ring
