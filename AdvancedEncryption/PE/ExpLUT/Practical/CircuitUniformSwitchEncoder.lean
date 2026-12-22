import PE.ExpLUT.Practical.CircuitUniformSwitchUnary

/-! The second fixed controller accepts a numerical request alone.
Both the layout and the arithmetic blocks have paid finite encodings. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

open RationalTape (Layout Work encWork encLayout)
open ComputableTidilyInPolyTime

abbrev Raw := Layout × Work
abbrev encRaw := encPair encLayout encWork
def materialize (a : Raw) := Cached.prepare a.1 a.2

theorem raw_pt : ComputableTidilyInPolyTime materialize encRaw encBits := by
  have e : materialize = fun a : Raw => prepare (RationalTape.expand a.1 a.2) :=
    funext fun a => Cached.prepare_eq a.1 a.2
  rw [e]
  have y := snd encLayout encWork
  exact prepare_pt.comp (prod y.fst' (prod (RationalTape.render_pt (fst _ _) y.snd'.fst') y.snd'.snd'))

structure Encoder where
  device : Device
  c : ℕ
  e : ℕ
  run : ∀ u x n, (encWork x).length ≤ n →
    (device.staged (Virtual.data encLayout u) c e n).run (encWork x) =
      PMF.pure (materialize (u,x))

theorem encoder : Nonempty Encoder := by
  obtain ⟨d,c,e,u,v,a⟩ := Device.obtain_device (pipeline raw_pt)
  refine ⟨d,c,e,?_⟩
  intro t x n h
  rw [Device.exact]
  exact a.exact_run t x n h

namespace Encoder
variable (A : Encoder) (u : Layout)
def installed := A.device.staged (Virtual.data encLayout u) A.c A.e

theorem clock (n : ℕ) : (A.installed u n).time =
    2*(A.c*((Virtual.data encLayout u).length+n+1)^A.e) := rfl

theorem description (n : ℕ) :
    let k := A.device.tapes
    let s := Virtual.states A.device.states (Virtual.data encLayout u).length
    (A.installed u n).descLen = 6*s*3^k*(4+4*k+s.size) := by
  dsimp only
  rw [installed,Device.desc_eq,Virtual.staged,Virtual.description,Nat.card_fin]

theorem deterministic (n : ℕ) : (A.installed u n).Deterministic := Device.deterministic _ _
theorem constant (n : ℕ) : (A.installed u n).descLen = (A.installed u 0).descLen :=
  (A.description u n).trans (A.description u 0).symm

theorem cost : PolyCost (fun i => (A.installed u i).cost) A.e := by
  have a : PolyCost (fun n => n) 1 := ⟨1,fun n => by simp⟩
  have l := ((PolyCost.const (Virtual.data encLayout u).length).add a).add (PolyCost.const 1)
  have t := (PolyCost.const 2).mul ((PolyCost.const A.c).mul (l.pow A.e))
  apply ((t.add (PolyCost.const (A.installed u 0).descLen)).weaken (b := A.e) (by simp)).mono
  intro n
  rw [Machine.cost,A.clock,A.constant u n]

theorem family {L : ℕ → Layout} {N : ℕ → ℕ} {g : ℕ}
    (v : PolyCost (fun i => (Virtual.data encLayout (L i)).length) g) (w : PolyCost N g) :
    Virtual.Charges (fun i => A.installed (L i) (N i)) g A.e :=
  A.device.charges (Virtual.charges A.device.model A.c A.e v w)

end Encoder

open RationalTape (Job describe)
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (z : Initialized J.profile f)

theorem dual (A : Builder) (D : Encoder) (a : Job J k)
    (ht : a.depth ≤ n) (hr : a.query.2.2 ≤ n) :
    let b := board h z k
    let u := describe p J.data.bits k
    let x := (D.installed u a.publicTape.length).run a.publicTape
    let y := (A.installed b n).run (encUnary n)
    x = PMF.pure (command a.d a.depth a.query) ∧ y = PMF.pure (build (b,n)) ∧
    x.bind (fun w => y.bind (fun q => (load q).run w)) = PMF.pure (a.image h z) ∧
    Tables.Result (fun _ => generator b n) (command a.d a.depth a.query) (a.image h z) (a.target h) := by
  have w := D.run (describe p J.data.bits k) a.args _ le_rfl
  rw [materialize,Cached.prepare_eq,Job.args,RationalTape.expand_eq _ a.agree] at w
  have v := registers h z a.d (Depth.resize h a.pos) a.query ht hr
  have e : a.image h z = Calibrated.generate h z k (Calibrated.input a.depth a.d a.query) := by
    rw [Job.image,RationalTape.generate,Function.comp_apply,Job.args,RationalTape.expand_eq _ a.agree]
  have x : (D.installed (describe p J.data.bits k) a.publicTape.length).run a.publicTape =
      PMF.pure (command a.d a.depth a.query) := w
  refine ⟨x,A.unary _ _,?_,?_⟩
  · rw [x,A.unary,PMF.pure_bind,PMF.pure_bind,load_ok,e]
    exact v.build _ le_rfl
  · rw [e]; exact v

end ExpLUTSaved.Uniform.Switch
