import PE.ExpLUT.Practical.CircuitUniformDepthReplay

/-! The compiled machine depends on the tape alone, including its random
tape length. The semantic stage is used only in the correctness theorem. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Assembler
variable {r : ℕ} {s : Stage} {b : List Bool}

private theorem num_bound (b : List Bool) :
    (num b).1 ≤ b.length ∧ (num b).2.length ≤ b.length := by
  induction b with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x b ih =>
    cases x <;> simp only [num,List.length_cons] <;> omega

private theorem read_bound (r n : ℕ) (b : List Bool) : (readMany r n b).length ≤ n := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    cases b with
    | nil => exact Nat.zero_le _
    | cons x b => exact Nat.succ_le_succ (ih _)

theorem decode_bound (b : List Bool) :
    (decode b).coins ≤ b.length ∧ (decode b).radius ≤ b.length ∧
    (decode b).gates.length ≤ b.length := by
  obtain ⟨a,c⟩ := num_bound b
  obtain ⟨d,e⟩ := num_bound (num b).2
  refine ⟨a,d.trans c,?_⟩
  rw [Dump.gates,List.length_map]
  exact (read_bound _ _ _).trans (e.trans c)

private theorem store_bound (x : List Bool) (z : Store) (g : List (Gate r)) :
    (g.foldl (evalGate x) z).out.length ≤ z.out.length + g.length := by
  induction g generalizing z with
  | nil => simp
  | cons a g ih =>
    have m : (evalGate x z a).out.length ≤ z.out.length + 1 := by
      unfold evalGate update
      simp only [List.length_append]
      apply Nat.add_le_add_left
      cases (a.op z.acc x[z.cursor]? (z.mem a.address.val)).emit <;> simp
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by omega)

noncomputable def semantics (b : List Bool) : Stage where
  inputBound := b.length
  coinCount := (decode b).coins
  outputBound := (decode b).gates.length
  eval x w := eval x (decode b).gates w
  bounded x w := by
    unfold eval
    exact (store_bound _ _ _).trans (by simp)

def circuit (b : List Bool) : Circuit (semantics b) :=
  ⟨_,(decode b).gates,fun _ _ _ _ => rfl⟩

noncomputable def compile (b : List Bool) := (program (circuit b)).compile

structure Implements (b : List Bool) (s : Stage) : Prop where
  coins : (decode b).coins = s.coinCount
  words : ∀ x w, w.length = s.coinCount → eval x (decode b).gates w = s.eval x w

def Implements.circuitFor (v : Implements b s) : Circuit s :=
  ⟨_,(decode b).gates,fun x w _ l => v.words x w l⟩

theorem Implements.compile_eq (v : Implements b s) :
    compile b = (program v.circuitFor).compile := by
  unfold compile CoinLoader.Program.compile
  change CoinLoader.machine _ _ (decode b).coins _ = _
  rw [v.coins]
  rfl

theorem Implements.law (v : Implements b s) (x : List Bool) :
    (compile b).run x = s.law x ∧
    ∀ tape : List Bool, tape.length = (compile b).time →
      FiniteTM.replay (compile b) x tape = pure (true,s.eval x (tape.take s.coinCount)) := by
  rw [v.compile_eq]
  have w : ExpLUTSaved.EncNet.AllWords v.circuitFor := v.words
  obtain ⟨a,f⟩ := ExpLUTSaved.EncNet.allLaw w x
  refine ⟨a,?_⟩
  intro tape ht
  change tape.length = s.coinCount+(s.coinCount+2+(program v.circuitFor).time) at ht
  have l := f (tape.take s.coinCount) (tape.drop s.coinCount)
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
  rwa [List.take_append_drop] at l

theorem Implements.deterministic (v : Implements b s) (h : s.coinCount = 0) :
    (compile b).Deterministic := by
  rw [v.compile_eq]
  exact CoinLoader.Program.deterministic _ h

structure Budget (B : ℕ → List Bool) (d : ℕ) : Prop where
  bits : PolyCost (fun i => (B i).length) d
  coins : PolyCost (fun i => (decode (B i)).coins) d
  gates : PolyCost (fun i => (decode (B i)).gates.length) d
  cells : PolyCost (fun i => (decode (B i)).radius + 1) d
  states : PolyCost (fun i => (compile (B i)).states) (2*d)
  clock : PolyCost (fun i => (compile (B i)).time) (2*d)
  description : PolyCost (fun i => (compile (B i)).descLen) (4*d)
  cost : PolyCost (fun i => (compile (B i)).cost) (4*d)

local notation "cn" => PolyCost.const
theorem poly {B : ℕ → List Bool} {d : ℕ} (h : PolyCost (fun i => (B i).length) d) :
    Budget B d := by
  let C := fun i => circuit (B i)
  have one := cn 1
  have two := cn 2
  have n : PolyCost (fun i => (semantics (B i)).coinCount) d :=
    h.mono fun i => (decode_bound _).1
  have g : PolyCost (fun i => (C i).gates.length) d :=
    h.mono fun i => (decode_bound _).2.2
  have c : PolyCost (fun i => (C i).cells) d :=
    ((h.add one).weaken (by simp)).mono fun i => Nat.add_le_add_right (decode_bound _).2.1 _
  have b := (g.mul ((two.mul c).add one)).add one
  have st := two.mul (n.add one) |>.add (b.mul two)
  have tm := n.add ((n.add two).add b)
  have de := (((cn 6).mul st).mul (cn 3)).mul ((cn 8).add st)
  exact ⟨h,n,g,c,(st.weaken (b := 2*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).2.1),
    (tm.weaken (b := 2*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).1),
    (de.weaken (b := 4*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).2.2),
    (polynomial C g c n).weaken (by simp; omega)⟩

end Assembler
end ExpLUTSaved.Uniform
