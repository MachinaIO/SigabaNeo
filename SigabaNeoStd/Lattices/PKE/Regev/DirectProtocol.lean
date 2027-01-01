import SigabaNeoStd.Lattices.PKE.Regev.DirectRun
import SigabaNeoStd.Circuit.Direct.Draws

/-! Interaction laws for the two randomized algorithms. These reduce
realization to bit equations on each reachable phase of a driver. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit Cslib Circuit.Ops Circuit.Direct
open Regev.Math (dim width rows noise)
set_option autoImplicit false

def seedAt (k : Nat) (x : List Bool) := extractBits x (2*k+2) k

def seedBlock (k : Nat) : Block :=
  .wires fun i => .input (2*(2*k+2+2*i)+1)

def encRequest (k : Nat) : Driver := request (0 : Fin 2) k (fun _ => seedBlock k)

theorem encRequest_emits (k : Nat) (x : List Bool) :
    (encRequest k).Emits [x] (.inr (.inr (0, seedAt k x)) : Event 2) := by
  apply request_emits _ _ _ _ _ (by simp [seedAt])
  intro i hi
  change (encodeTuple [x]).getD (2*(2*k+2+2*i)+1) false = _
  rw [frame_get]
  simp [seedAt,extractBits,List.getD,hi]

/-- The result after the oracle reply and all coin replies, with the
same padding as the registry even for malformed inputs. -/
def encOutput (k : Nat) (x y cs : List Bool) : List Bool :=
  let n := dim k
  let w := width k
  let m := rows k
  let p := k+m*w
  let a := chunks (m*n) w y
  let r := chunks m 1 cs
  let b := chunks m w (((extractBits x (2*k+2) p).drop k).take (m*w))
  let mu := (((chunks (2*k+2*p+5) 1 x).drop (2*k+2*p+3)).take 1).headD 0
  let u := (List.range n).map fun j =>
    (sumRange m fun i => r.getD i 0 * a.getD (i*n+j) 0) % 2^w
  let v := ((sumRange m fun i => r.getD i 0 * b.getD i 0) + mu * (2^w/2)) % 2^w
  let ct := fit (n*w) (bitsToNats (unchunk w u)) ++ fit w (bitsToNats (unchunk w [v]))
  let out := bitsToNats (frameBits (natsToBits (fit (n*w+w) ct)))
  Program.wordOf [(out,1)]

set_option maxHeartbeats 600000 in
theorem encProtocol (κ : Nat) (x : List Bool) :
    (prog κ "Enc").runOracle x =
      .liftBind (.inr (0, seedAt κ x) : Query 2) (fun y =>
        ProbOracleComp.sample (Program.coins (rows κ)) >>= fun cs => pure (encOutput κ x y cs)) := by
  have hp : 0 < rows κ * width κ := by
    have : 0 < rows κ := by simp [rows]
    have : 0 < width κ := by simp [width]
    positivity
  have hP : 0 < κ + rows κ * width κ := by omega
  have hs : 2 * κ + 2 + 2 * (κ + rows κ * width κ) ≤
      2 * κ + 2 * (κ + rows κ * width κ) + 5 := by omega
  have hs2 : 2 * κ + 2 * (κ + rows κ * width κ) + 3 + 1 ≤
      2 * κ + 2 * (κ + rows κ * width κ) + 5 := by omega
  simp only [prog, Program.runOracle, algorithm?_enc, Implementation.run, body_enc,
    ↓all_decide_lt]
  simp only [encAlg, encBody]
  regev_run [hP, hs]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, buffer?_eq, regev_buffers, hP, hs, List.lookup]; done)
  regev_run [hP, hs, hs2, extract_read x (2*κ+2) (κ+rows κ*width κ) _ hs,
    take_bitsToNats,drop_bitsToNats,extractBits_length,natsToBits_bitsToNats,wordOf_single,
    flatMap_bitsBE_one_bitsToNats,mod_two_pow_lt]
  have bound (n t : Nat) : ∀ v ∈ ((chunks n 1 x).drop t).take 1, v < 2^1 :=
    fun _ hv => lt_of_mem_chunks (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have seed : (extractBits x (2*κ+2) (κ+rows κ*width κ)).take κ = seedAt κ x := by
    simp only [seedAt,extractBits,← List.map_take,List.take_range,min_eq_left (Nat.le_add_right _ _)]
  simp only [(fun n t => eq_true (bound n t)),↓reduceIte,pure_bind,OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, seed]
  rfl

/-- The three proof obligations for a single physical encryption driver.
Only the first phase needs the public key seed. -/
theorem enc_from_phases (k : Nat) (d : Driver)
    (query : ∀ x, (d.controller (ops := 2)).read [x] =
      ((encRequest k).controller (ops := 2)).read [x])
    (draws : ∀ x y (rs : List (Fin 2)), rs.length < rows k →
      d.Emits ([x,y] ++ coinFrames rs) (.inr (.inl 1) : Event 2))
    (finish : ∀ x y (rs : List (Fin 2)), rs.length = rows k →
      d.Emits ([x,y] ++ coinFrames rs) (.inl (encOutput k x y (rs.map coinValue)) : Event 2)) :
    d.controller.Implements (prog k "Enc") := by
  intro x
  rw [encProtocol]
  apply Controller.Executes.ask
  · exact (query x).trans (encRequest_emits k x).read
  intro y
  apply draw_sequence
  · exact draws x y
  · exact fun rs h => Driver.done (finish x y rs h)


def keyOutput (k : Nat) (seed y sk errors : List Bool) : List Bool :=
  let n := dim k
  let w := width k
  let m := rows k
  let eta := noise k
  let a := chunks (m*n) w y
  let s := chunks n w sk
  let e := (List.range m).map fun j =>
    cbdValue w eta ((errors.drop (j*(eta+eta))).take (eta+eta))
  let b := (List.range m).map fun i =>
    (e.getD i 0 + sumRange n (fun j => a.getD (i*n+j) 0 * s.getD j 0)) % 2^w
  let pk := fit (k+m*w) (chunks k 1 seed ++ fit (m*w) (bitsToNats (unchunk w b)))
  let secret := fit (n*w) (fit (n*w) (bitsToNats (unchunk w s)))
  Program.wordOf [(bitsToNats (frameBits (natsToBits pk)) ++
    bitsToNats (frameBits (natsToBits secret)), 1)]

set_option maxHeartbeats 850000 in
theorem keyProtocol (κ : Nat) (x : List Bool) :
    (prog κ "KeyGen").runOracle x = (do
      let seed ← ProbOracleComp.sample (Program.coins κ)
      let y ← queryW (0, Program.wordOf [(chunks κ 1 seed,1)])
      let sk ← ProbOracleComp.sample (Program.coins (dim κ * width κ))
      let errors ← ProbOracleComp.sample (Program.coins (rows κ * (noise κ + noise κ)))
      pure (keyOutput κ seed y sk errors)) := by
  have h1 : 2 * (κ + rows κ * width κ) + 1 ≤
      2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 := by omega
  have h2 : 2 * (κ + rows κ * width κ) + 1 + (2 * (dim κ * width κ) + 1) ≤
      2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 := by omega
  have h3 : 2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 -
      (2 * (κ + rows κ * width κ) + 1) - (2 * (dim κ * width κ) + 1) = 0 := by omega
  simp only [prog, Program.runOracle, algorithm?_keyGen, Implementation.run,
    body_keyGen, ↓all_decide_lt]
  simp only [kgAlg, kgBody]
  regev_run [h1, h2]
  simp only [OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind]
  simp only [h3,List.replicate_zero,List.append_nil,List.map_cons,
    List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left]
  rfl

abbrev Replies := List (Fin 2)

def drawPhase (d : Driver) (h : List (List Bool)) (n : Nat) : Prop :=
  ∀ rs : Replies, rs.length < n →
    d.Emits (h ++ coinFrames rs) (.inr (.inl 1) : Event 2)

theorem key_from_phases (k : Nat) (d : Driver)
    (seed : ∀ x, drawPhase d [x] k)
    (query : ∀ x (r : Replies), r.length = k →
      d.Emits ([x] ++ coinFrames r) (.inr (.inr (0,r.map coinValue)) : Event 2))
    (secret : ∀ x (r : Replies) y, r.length = k →
      drawPhase d (([x] ++ coinFrames r) ++ [y]) (dim k * width k))
    (errors : ∀ x (r : Replies) y (s : Replies), r.length = k → s.length = dim k * width k →
      drawPhase d ((([x] ++ coinFrames r) ++ [y]) ++ coinFrames s)
        (rows k * (noise k + noise k)))
    (finish : ∀ x (r : Replies) y (s e : Replies), r.length = k → s.length = dim k * width k →
      e.length = rows k * (noise k + noise k) →
      d.Emits (((([x] ++ coinFrames r) ++ [y]) ++ coinFrames s) ++ coinFrames e)
        (.inl (keyOutput k (r.map coinValue) y (s.map coinValue) (e.map coinValue)) : Event 2)) :
    d.controller.Implements (prog k "KeyGen") := by
  intro x
  rw [keyProtocol]
  apply draw_sequence _ _ _ _ (seed x)
  intro r hr
  have len : (r.map coinValue).length = k := by simp [hr]
  simp only [wordOf_single,chunks_one_of_length len,flatMap_bitsBE_one_bitsToNats]
  apply Driver.ask (query x r hr)
  intro y
  apply draw_sequence _ _ _ _ (secret x r y hr)
  intro s hs
  apply draw_sequence _ _ _ _ (errors x r y s hr hs)
  exact fun e he => Driver.done (finish x r y s e hr hs he)

end SigabaNeo.Lattices.PKE.Regev
