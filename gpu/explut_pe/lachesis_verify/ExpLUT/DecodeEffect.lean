import ExpLUT.ReplayBytes

/-! Exact write projection of the decoder. The sparse overlay and the
snapshot are both updated by this projection. It includes the zero-filled
auxiliary towers, the decision byte and the unchanged exterior. -/

namespace ExpLUT
open Replay LachesisReplayLink
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace Checked

def mutates : Access → Bool
  | .write .. | .write8 .. => true
  | _ => false

def writable (h : Heap) : Access → Prop
  | .write a _ => CoveredBytes h a 8
  | .write8 a _ => CoveredBytes h a 1
  | _ => True

def phaseWord (p : PhaseInput) (n i : Nat) := if i < n then p.phase i 4 else 0

def phaseWrite (p : PhaseInput) (n i : Nat) :=
  Access.write (p.res+64*n+8*i) (phaseWord p n i)

def WritesPhase (p : PhaseInput) (n bit : Nat) (tr : List Access) :=
  tr.filter mutates = (List.range (2*n)).map (phaseWrite p n) ++ [.write8 (p.res+80*n) bit]

def Output (p : PhaseInput) (n bit : Nat) (before after : ByteMemory) :=
  HoldsArray after (p.res+64*n) (2*n) (phaseWord p n) ∧
  (after (p.res+80*n)).map Fin.val = some bit ∧
  ∀ x, x < p.res+64*n ∨ p.res+80*n < x → after x = before x

private theorem wordBound {p : PhaseInput} {n : Nat} (can : p.Canonical n) (i : Nat) :
    phaseWord p n i < B := by
  unfold phaseWord
  split
  next hi =>
    obtain ⟨hy,_,hq,_⟩ := can i hi
    rw [PhaseInput.phase]
    exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · decide

private def rawStore (p : PhaseInput) (n i : Nat) :=
  Access.write (address p.res (64*n+8*i)) (phaseWord p n i % B)

private theorem projection {p : PhaseInput} {n bit : Nat} {front : List Access}
    (space : p.res+80*n < B) (can : p.Canonical n)
    (phase : front.filter mutates = (List.range (2*n)).map (rawStore p n))
    (cs : List TailCmd) (table : Int → Nat) :
    WritesPhase p n bit ((front ++ cs.flatMap (TailCmd.access p.ring table)) ++
      [.write8 (address p.res (80*n)) bit]) := by
  have loads : (cs.flatMap (TailCmd.access p.ring table)).filter mutates = [] := by
    induction cs with
    | nil => rfl
    | cons c cs ih => cases c <;> simp [TailCmd.access,mutates,ih]
  unfold B at space
  have stores : (List.range (2*n)).map (rawStore p n) =
      (List.range (2*n)).map (phaseWrite p n) := by
    apply List.map_congr_left
    intro i hi
    replace hi := List.mem_range.mp hi
    rw [rawStore,phaseWrite,Nat.mod_eq_of_lt (wordBound can i)]
    congr 1
    unfold address Lachesis.ofInt
    omega
  have e : address p.res (80*n) = p.res+80*n := by unfold address Lachesis.ofInt; omega
  rw [WritesPhase,List.filter_append,List.filter_append,loads,phase,stores,e,List.append_nil]
  rfl

end Checked
open Checked
variable {p : PhaseInput} {n bit : Nat} {tr : List Access} {h : Heap}

theorem decode_small_writes (space : p.res+5120 < B) (can : p.Canonical 64)
    (t : DecodeTail) (table : Int → Nat) (b : Nat) :
    WritesPhase p 64 b (decodeTrace p 4 36864 74752 5120 t table b) := by
  exact projection (n := 64) (front := phaseTrace p 4 36864 74752) space can
    (by rfl) t.commands table

theorem decode_noisy_writes (space : p.res+8960 < B) (can : p.Canonical 112)
    (t : DecodeTail) (table : Int → Nat) (b : Nat) :
    WritesPhase p 112 b (decodeTrace p 7 263424 528640 8960 t table b) := by
  exact projection (n := 112) (front := phaseTrace p 7 263424 528640) space can
    (by rfl) t.commands table

theorem decode_writable (writes : WritesPhase p n bit tr)
    (room : CoveredBytes h (p.res+64*n) (16*n+1)) :
    ∀ x ∈ tr, writable h x := by
  intro x hx
  by_cases keep : mutates x = true
  · have hw := List.mem_filter.mpr ⟨hx,keep⟩
    rw [writes,List.mem_append] at hw
    rcases hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      replace hi := List.mem_range.mp hi
      intro j hj
      rw [Nat.add_assoc]
      exact room _ (by omega)
    · rw [List.mem_singleton.mp hw]
      intro j hj
      rw [show p.res+80*n+j = p.res+64*n+(16*n+j) by omega]
      exact room _ (by omega)
  · cases x <;> simp [mutates,writable] at *

theorem decode_output (writes : WritesPhase p n bit tr) (can : p.Canonical n)
    (small : bit < 256) (u : ByteMemory) : Output p n bit u (tr.foldl decodeStore u) := by
  have trim : tr.foldl decodeStore u = (tr.filter mutates).foldl decodeStore u := by
    rw [List.foldl_filter]
    have eq : (fun (x : ByteMemory) (y : Access) =>
        if mutates y then decodeStore x y else x) = decodeStore := by
      funext x y
      cases y <;> rfl
    rw [eq]
  rw [trim,writes,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]
  let v := publishWords u (p.res+64*n) (phaseWord p n) (List.range (2*n))
  change Output p n bit u (decodeStore v (.write8 (p.res+80*n) bit))
  have pub : HoldsArray v (p.res+64*n) (2*n) (phaseWord p n) ∧
      UnchangedOutside u v (p.res+64*n) (2*n) :=
    publishWords_array (.refl _) _ _ _ (fun i _ => wordBound can i)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨(pub.1 i hi).1,fun j hj => ?_⟩
    simp only [decodeStore]
    split
    · omega
    exact (pub.1 i hi).2 j hj
  · simp [decodeStore,byteOf,Lachesis.bits,Nat.mod_eq_of_lt small]
  · intro x hx
    simp only [decodeStore]
    split
    · omega
    exact pub.2 x (by omega)

#print axioms decode_small_writes
#print axioms decode_noisy_writes
#print axioms decode_writable
#print axioms decode_output

end ExpLUT
